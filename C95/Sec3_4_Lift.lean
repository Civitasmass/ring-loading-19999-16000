module

public import C95.Sec2_Splices

/-! §§3–4. The two odd cycles, a fixed mesh history, and the two lifts.
All comparisons of projected heights use the same history and the same lifts. -/
@[expose] public section
noncomputable section

namespace C95

def OnMesh (t : ℝ) : Prop := ∃ j : ℤ, t = (j : ℝ) / 13
def Mesh (t : ℝ) : Prop := Label t ∧ OnMesh t
def InnerMesh (t : ℝ) : Prop := 10 ≤ |t| ∧ |t| ≤ Qval - 10

theorem OnMesh.int (j : ℤ) : OnMesh j := ⟨13 * j, by push_cast; ring⟩
theorem OnMesh.sub {s t : ℝ} (hs : OnMesh s) (ht : OnMesh t) : OnMesh (s - t) := by
  obtain ⟨j, rfl⟩ := hs
  obtain ⟨k, rfl⟩ := ht
  exact ⟨j - k, by push_cast; ring⟩

theorem OnMesh.add {s t : ℝ} (hs : OnMesh s) (ht : OnMesh t) : OnMesh (s + t) := by
  obtain ⟨j, rfl⟩ := hs
  obtain ⟨k, rfl⟩ := ht
  exact ⟨j + k, by push_cast; ring⟩

theorem mesh_Q : OnMesh Qval := by simpa [Qval] using OnMesh.int 4000

def MeshIdx := {j : ℤ // 26 ≤ |j| ∧ |j| ≤ 51974}

namespace MeshIdx
instance : Finite MeshIdx := by
  let f (j : MeshIdx) : Fin 103949 :=
    ⟨(j.val + 51974).toNat, by have := abs_le.mp j.property.2; omega⟩
  apply Finite.of_injective f
  intro j k e
  have h := congrArg Fin.val e
  dsimp [f] at h
  have := abs_le.mp j.property.2
  have := abs_le.mp k.property.2
  exact Subtype.ext (by omega)

instance : Fintype MeshIdx := Fintype.ofFinite _

def valR (j : MeshIdx) : ℝ := (j.val : ℝ) / 13

theorem mesh (j : MeshIdx) : Mesh j.valR := by
  have h : (26 : ℝ) ≤ |(j.val : ℝ)| ∧ |(j.val : ℝ)| ≤ 51974 := by
    exact_mod_cast j.property
  refine ⟨?_, j.val, rfl⟩
  rw [Label, valR, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 13)]
  constructor <;> linarith

theorem mem_iff {t : ℝ} : (∃ j : MeshIdx, j.valR = t) ↔ Mesh t := by
  constructor
  · rintro ⟨j, rfl⟩; exact j.mesh
  · rintro ⟨h, j, rfl⟩
    rw [Label, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 13)] at h
    have hj : (26 : ℝ) ≤ |(j : ℝ)| ∧ |(j : ℝ)| ≤ 51974 := by constructor <;> linarith
    exact ⟨⟨j, by exact_mod_cast hj⟩, rfl⟩

theorem injective : Function.Injective valR := by
  intro j k e
  unfold valR at e
  exact Subtype.ext (Int.cast_injective (div_left_inj₀ (by norm_num : (13 : ℝ) ≠ 0) |>.mp e))

end MeshIdx

def Half (s : ℝ) : Prop := (2 ≤ s ∧ s ≤ Qval - 2) ∧ OnMesh s

namespace Half
variable {s : ℝ}
theorem pos (h : Half s) : 0 < s := by linarith [h.1]
theorem mesh (h : Half s) : Mesh s := ⟨by simpa [Label, abs_of_pos h.pos] using h.1, h.2⟩
theorem other (h : Half s) : Mesh (s - Qval) := by
  refine ⟨?_, h.2.sub mesh_Q⟩
  rw [Label, abs_of_neg (by linarith [h.1])]
  constructor <;> linarith [h.1]
theorem of_neg (h : Mesh s) (hn : s < 0) : Half (s + Qval) := by
  have ht := h.1
  rw [Label, abs_of_neg hn] at ht
  exact ⟨⟨by linarith, by linarith⟩, h.2.add mesh_Q⟩
theorem of_pos (h : Mesh s) (hp : 0 < s) : Half s :=
  ⟨by simpa [Label, abs_of_pos hp] using h.1, h.2⟩
theorem left : Half 2 := ⟨by norm_num [Qval], by simpa using OnMesh.int 2⟩
theorem right : Half (Qval - 2) := ⟨by norm_num [Qval], mesh_Q.sub left.2⟩
theorem mid : Half (Qval / 2) := ⟨by norm_num [Qval], by
  convert OnMesh.int 2000 using 1; norm_num [Qval]⟩
end Half

theorem Mesh.antipode {t : ℝ} (ht : Mesh t) :
    Mesh (if 0 < t then t - Qval else t + Qval) := by
  split
  · exact (Half.of_pos ht ‹_›).other
  · exact (Half.of_neg ht (by rcases ht.1.cases with h | h <;> linarith)).mesh

/-! ### A common indexing of the reflected, reversed cycles -/

abbrev M : ℕ := 3997
abbrev OddIdx := Fin M

def cycNext (i : OddIdx) : OddIdx :=
  if h : i.val + 1 < M then ⟨i.val + 1, h⟩ else 0

theorem cycNext_bijective : Function.Bijective cycNext := by
  suffices h : Function.Injective cycNext from ⟨h, Finite.surjective_of_injective h⟩
  intro i j e
  apply Fin.ext
  have h := congrArg Fin.val e
  simp only [cycNext] at h
  split at h <;> split at h <;> simp only [Fin.val_zero] at h <;> omega

theorem sum_next_sub (f : OddIdx → ℝ) : ∑ i, (f (cycNext i) - f i) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Finset.sum_bijective _ cycNext_bijective (by simp) (fun _ _ => rfl)

/-- Index zero is the tail of the exceptional edge on each cycle.
`true` selects the positive cycle and `false` the negative cycle. -/
def oddInt (pos : Bool) (i : OddIdx) : ℤ :=
  if i.val = 0 then (if pos then 2 else -3998)
  else if i.val % 2 = (if pos then 1 else 0) then 3999 - (i.val : ℤ)
  else -1 - (i.val : ℤ)

def oddCycle (pos : Bool) (i : OddIdx) : ℝ := oddInt pos i
abbrev posCycle := oddCycle true
abbrev negCycle := oddCycle false

theorem odd_mesh (pos : Bool) (i : OddIdx) : Mesh (oddCycle pos i) := by
  have hi : i.val < 3997 := i.isLt
  have h : 2 ≤ |oddInt pos i| ∧ |oddInt pos i| ≤ 3998 := by
    rw [le_abs, abs_le]
    unfold oddInt
    cases pos <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
      split_ifs <;> omega
  refine ⟨?_, OnMesh.int _⟩
  norm_num [Label, Qval, oddCycle]
  exact_mod_cast h

theorem odd_injective (pos : Bool) : Function.Injective (oddCycle pos) := by
  intro i j e
  apply Fin.ext
  have h : oddInt pos i = oddInt pos j := Int.cast_injective e
  have hi : i.val < 3997 := i.isLt
  have hj : j.val < 3997 := j.isLt
  unfold oddInt at h
  cases pos <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;>
    split_ifs at h <;> omega

theorem odd_disjoint (i j : OddIdx) : posCycle i ≠ negCycle j := by
  intro e
  have h : oddInt true i = oddInt false j := Int.cast_injective e
  have hi : i.val < 3997 := i.isLt
  have hj : j.val < 3997 := j.isLt
  simp only [oddInt, Bool.false_eq_true, ite_true, ite_false] at h
  split_ifs at h <;> omega

def oddReverse (i : OddIdx) : OddIdx :=
  ⟨if i.val ≤ 1 then 1 - i.val else 3998 - i.val, by unfold M; split <;> omega⟩

theorem neg_reflection (i : OddIdx) : negCycle i = -posCycle (oddReverse i) := by
  have hi : i.val < 3997 := i.isLt
  suffices h : oddInt false i = -oddInt true (oddReverse i) by
    rw [negCycle, posCycle, oddCycle, oddCycle, h, Int.cast_neg]
  simp only [oddInt, oddReverse, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> omega

theorem oddReverse_next (i : OddIdx) : cycNext (oddReverse (cycNext i)) = oddReverse i := by
  have hi : i.val < 3997 := i.isLt
  have hm : M = 3997 := rfl
  have e (j : OddIdx) : (cycNext j).val = if j.val + 1 < M then j.val + 1 else 0 := by
    unfold cycNext; split <;> simp_all only [Fin.val_zero]
  have r (j : OddIdx) : (oddReverse j).val =
      if j.val ≤ 1 then 1 - j.val else 3998 - j.val := rfl
  apply Fin.ext
  simp only [e, r]
  split_ifs <;> omega

theorem odd_exception :
    posCycle 0 = 2 ∧ posCycle (cycNext 0) = Qval - 2 ∧
    negCycle 0 = -Qval + 2 ∧ negCycle (cycNext 0) = -2 := by
  norm_num [oddCycle, posCycle, negCycle, oddInt, cycNext, M, Qval]

theorem cross_antipodes :
    posCycle 0 - negCycle 0 = Qval ∧ posCycle (cycNext 0) - negCycle (cycNext 0) = Qval := by
  obtain ⟨a, b, c, d⟩ := odd_exception
  constructor <;> linarith

/-- The nonexceptional steps are either a wrap or a step across zero. -/
def Across (x y : ℝ) : Prop :=
  (0 < x ∧ y < 0 ∧ y = x - Qval - 1) ∨ (x < 0 ∧ 0 < y ∧ y = x + Qval - 1)

theorem odd_across (pos : Bool) {i : OddIdx} (hi : i ≠ 0) :
    Across (oddCycle pos i) (oddCycle pos (cycNext i)) := by
  have h : (0 < oddInt pos i ∧ oddInt pos (cycNext i) < 0 ∧
      oddInt pos (cycNext i) = oddInt pos i - 4000 - 1) ∨
      (oddInt pos i < 0 ∧ 0 < oddInt pos (cycNext i) ∧
      oddInt pos (cycNext i) = oddInt pos i + 4000 - 1) := by
    have hlt : i.val < 3997 := i.isLt
    have hn : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hm : M = 3997 := rfl
    unfold cycNext
    split <;> cases pos <;>
      simp only [oddInt, Fin.val_zero, Bool.false_eq_true, ite_true, ite_false] <;>
      split_ifs <;> (first | contradiction | omega)
  unfold Across oddCycle Qval
  exact_mod_cast h

/-- The 1998 pairs are indexed in decreasing order of their even label. -/
theorem posCycle_pair (j : Fin 1998) :
    let i : OddIdx := ⟨2 * j.val + 1, by unfold M; omega⟩
    let p : ℝ := Qval - 2 - 2 * j.val
    posCycle i = p ∧ posCycle (cycNext i) = p - Qval - 1 ∧
      posCycle (cycNext (cycNext i)) = p - 2 := by
  intro i p
  have e : posCycle i = p := by
    have h : oddInt true i = 3998 - 2 * (j.val : ℤ) := by
      simp only [i, oddInt, ite_true]
      split_ifs <;> first | contradiction | omega
    rw [posCycle, oddCycle, h]
    push_cast
    unfold p Qval
    ring
  have hp : 0 < p := by
    have hj : (j.val : ℝ) < 1998 := by exact_mod_cast j.isLt
    unfold p
    linarith
  have he : i.val = 2 * j.val + 1 := rfl
  have hi : i.val + 1 < M := by unfold M; omega
  have hn : (cycNext i).val = i.val + 1 := by rw [cycNext, dite_eq_left hi]
  have h₁ : Across (posCycle i) (posCycle (cycNext i)) :=
    odd_across true (fun h => by have : i.val = 0 := congrArg Fin.val h; omega)
  have h₂ : Across (posCycle (cycNext i)) (posCycle (cycNext (cycNext i))) :=
    odd_across true (fun h => by have : (cycNext i).val = 0 := congrArg Fin.val h; omega)
  rw [e] at h₁
  obtain ⟨_, hn, h⟩ := h₁.resolve_right (fun h => hp.asymm h.1)
  obtain ⟨_, _, h'⟩ := h₂.resolve_left (fun h => hn.asymm h.1)
  exact ⟨e, h, by linarith⟩

theorem Across.spec {x y : ℝ} (h : Across x y) :
    x * y < 0 ∧ (|x| + |y| = Qval + 1 ∨ |x| + |y| = Qval - 1) ∧ rho (x - y) = Qval - 1 := by
  have hr : |x - y| = Qval + 1 ∨ |x - y| = Qval - 1 := by
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · left; rw [abs_of_pos (by linarith)]; linarith
    · right; rw [abs_of_neg (by linarith)]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rcases h with ⟨a, b, _⟩ | ⟨a, b, _⟩
    · exact mul_neg_of_pos_of_neg a b
    · exact mul_neg_of_neg_of_pos a b
  · rcases h with ⟨a, b, h⟩ | ⟨a, b, h⟩
    · rw [abs_of_pos a, abs_of_neg b]; left; linarith
    · rw [abs_of_neg a, abs_of_pos b]; right; linarith
  · rw [rho_eq_min (by rcases hr with h | h <;> linarith)]
    rcases hr with h | h <;> rw [h] <;> norm_num [Hval, Qval]

def oddStep (i : OddIdx) : ℝ := if i = 0 then qval else Qval - 1
def wrapBit (x y : ℝ) : ℤ := if 0 < x ∧ y < 0 then 1 else 0

theorem odd_step_pos (i : OddIdx) : 0 < oddStep i := by
  unfold oddStep; split <;> linarith

theorem odd_step_eq (pos : Bool) (i : OddIdx) :
    oddCycle pos (cycNext i) - oddCycle pos i +
      (wrapBit (oddCycle pos i) (oddCycle pos (cycNext i)) : ℝ) * Hval = oddStep i := by
  by_cases h : i = 0
  · subst i
    obtain ⟨a, b, c, d⟩ := odd_exception
    unfold posCycle at a b
    unfold negCycle at c d
    cases pos <;> norm_num [oddStep, wrapBit, a, b, c, d, Qval, Hval, qval]
  rw [oddStep, ite_eq_right h, wrapBit]
  rcases odd_across pos h with ⟨a, b, e⟩ | ⟨a, b, e⟩
  · rw [ite_eq_left ⟨a, b⟩, Int.cast_one]; linarith
  · rw [ite_eq_right (by simp [a.not_gt]), Int.cast_zero]; linarith

theorem odd_step_sum : (∑ i, oddStep i) = 1998 * Hval ∧
    (∑ i, oddStep i) = ((M : ℝ) - 1) * Hval / 2 := by
  have e (i : OddIdx) : oddStep i = Qval - 1 + (if i = 0 then (qval - (Qval - 1)) else 0) := by
    unfold oddStep; split <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul]
  norm_num [M, Qval, qval, Hval]

theorem sum_wrap (pos : Bool) :
    (∑ i, (wrapBit (oddCycle pos i) (oddCycle pos (cycNext i)) : ℝ)) = 1998 := by
  have h := odd_step_sum.1
  simp_rw [← odd_step_eq pos] at h
  rw [Finset.sum_add_distrib, sum_next_sub, ← Finset.sum_mul] at h
  linarith

namespace TwoRefContext
variable (C : TwoRefContext) {i : ℕ} {s t p z : ℝ}

/-! ### Short side. The isomorphism reversing the cycle is not used on paths. -/

private def Apart (p z : ℝ) : Prop :=
  (p < -Qval + Tval + 10 ∧ Qval - Tval - 10 < z) ∨
  (Qval - Tval - 10 < p ∧ z < -Qval + Tval + 10)

private def Together (p z : ℝ) : Prop :=
  (p < -Qval + Tval + 10 ∧ z < -Qval + Tval + 10) ∨
  (Qval - Tval - 10 < p ∧ Qval - Tval - 10 < z)

private theorem alternate (X : OddIdx → ℝ) (h : ∀ i, i ≠ 0 → Apart (X i) (X (cycNext i))) :
    Together (X 0) (X (cycNext 0)) := by
  let j (m : ℕ) (hm : m ≤ 1998) : OddIdx :=
    if he : 2 * m + 1 < M then ⟨2 * m + 1, he⟩ else 0
  have step (m : ℕ) (hm : m < 1998) : Together (X (j (m + 1) hm)) (X (j m hm.le)) := by
    let k : OddIdx := ⟨2 * m + 2, by unfold M; omega⟩
    have e : cycNext (j m hm.le) = k := by
      simp [cycNext, j, k, show 2 * m + 1 < M by unfold M; omega,
        show 2 * m + 1 + 1 < M by unfold M; omega]
    have e' : cycNext k = j (m + 1) hm := by
      simp only [cycNext, j, k, Nat.mul_succ]
    have ha := h (j m hm.le) (by simp [j, show 2 * m + 1 < M by unfold M; omega, Fin.ext_iff])
    have hb := h k (by simp [k, Fin.ext_iff])
    rw [e] at ha
    rw [e'] at hb
    rcases ha with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hb with ⟨c, d⟩ | ⟨c, d⟩
    · exfalso; linarith
    · exact .inl ⟨d, a⟩
    · exact .inr ⟨d, a⟩
    · exfalso; linarith
  have chain (m : ℕ) (hm : m ≤ 1998) : Together (X (j m hm)) (X (cycNext 0)) := by
    induction m with
    | zero =>
      rcases step 0 (by decide) with ⟨_, b⟩ | ⟨_, b⟩
      · exact .inl ⟨b, b⟩
      · exact .inr ⟨b, b⟩
    | succ m ih =>
      rcases step m hm with ⟨a, b⟩ | ⟨a, b⟩ <;>
        rcases ih (by omega) with ⟨c, d⟩ | ⟨c, d⟩
      · exact .inl ⟨a, d⟩
      · exfalso; linarith
      · exfalso; linarith
      · exact .inr ⟨a, d⟩
  exact chain 1998 le_rfl

private theorem short_apart (hi : i < C.n)
    (hd : 20 ≤ Hval - C.body[i].size ∧ Hval - C.body[i].size ≤ Tval)
    (hp : C.Track U_short i s p) (hz : C.Track U_short i t z)
    (ho : t * s ≤ 0) (hr : qval ≤ rho (t - s)) : Apart p z := by
  have h := C.pair_lower hi.le hz.label hp.label short_valid hz.path hz.control
    (C.short_budget hz.label) hp.path hp.control (C.short_budget hp.label)
  have hb := C.opposite_bridge hi short_valid hp hz (C.short_budget hz.label)
    (C.short_budget hp.label) ho
  have hg : C.body[i].size + qval - 6 < |p - z| := by
    rcases lt_abs.mp hb with hb | hb <;> linarith
  have a := hp.path.2.bounds
  have b := hz.path.2.bounds
  rcases lt_abs.mp hg with hg | hg
  · right; constructor <;> linarith
  · left; constructor <;> linarith

/-- For the large endpoint the cap is at most its modulus. The legal
outward step cannot be in either branch of a violation. -/
private theorem short_large (hi : i < C.n)
    (hd : 20 ≤ Hval - C.body[i].size ∧ Hval - C.body[i].size ≤ Tval)
    (hp : C.Track U_short i t p) (ht : |t| = Qval - 2) {b : Bool}
    (hl : C.body[i].Legal p b) : C.Can U_short i hi t p b := by
  by_contra hn
  have hk : C.kappa U_short t ≤ |t| := by rw [ht]; exact min_le_right _ _
  have hv : Nval - C.kappa U_short t < C.gap (i + 1) t (p + C.body[i].step b) :=
    lt_of_not_ge fun h => hn ⟨hl, h⟩
  have he := (C.outward hi (C.gap_gt_kappa hi.le hp.label short_valid hp.path.bridge)
    hp.control b hv).2.2
  have hw : C.gap (i + 1) t (p + C.body[i].step b) ≤ Nval :=
    strip_distance hl ((C.own t).mem _ hi)
  rcases lt_abs.mp (C.own_gap_bridge hi short_valid hp (C.short_budget hp.label))
    with h | h <;> linarith

private theorem short_exception (hi : i < C.n)
    (hd : 20 ≤ Hval - C.body[i].size ∧ Hval - C.body[i].size ≤ Tval)
    (hp : C.Track U_short i t p) (hz : C.Track U_short i s z)
    (ht : |t| = Qval - 2) (hs : |s| = 2) (hr : rho (t - s) = qval)
    (h : Together p z) :
    (p < 0 ∧ z < 0 ∧ qval - 6 < C.body[i].u) ∨
    (0 < p ∧ 0 < z ∧ qval - 6 < C.body[i].v) := by
  have h₁ := C.pair_lower hi.le hp.label hz.label short_valid hp.path hp.control
    (C.short_budget hp.label) hz.path hz.control (C.short_budget hz.label)
  have a := hp.path.2.bounds
  have b := hz.path.2.bounds
  have h₂ : |z - p| < Qval + Tval + 10 := by
    rw [abs_lt]; rcases h with h | h <;> constructor <;> linarith
  have hn (bit : Bool) (hin : Inward p z bit) : ¬ C.body[i].Legal p bit := by
    intro hl
    have hb := C.larger_inward_bridge hi short_valid hz hp (C.short_budget hp.label)
      hin (C.short_large hi hd hp ht hl) (by linarith)
    rcases lt_abs.mp hb with hb | hb <;> linarith
  have u := C.body[i].hu
  have v := C.body[i].hv
  unfold Row.size at hd
  rw [lt_abs] at h₁
  rcases h with h | h
  · left
    have e : z ≤ p := by
      by_contra! e
      exact hn true e.le ((Row.legal_up hp.path.2).mpr (by linarith))
    have h' := hn false e
    rw [Row.legal_down hp.path.2] at h'
    refine ⟨by linarith, by linarith, ?_⟩
    rcases h₁ with h₁ | h₁ <;> linarith
  · right
    have e : p ≤ z := by
      by_contra! e
      exact hn false e.le ((Row.legal_down hp.path.2).mpr (by linarith))
    have h' := hn true e
    rw [Row.legal_up hp.path.2] at h'
    refine ⟨by linarith, by linarith, ?_⟩
    rcases h₁ with h₁ | h₁ <;> linarith

theorem no_short_marked_row (i : ℕ) (hi : i < C.n) :
    ¬ (20 ≤ Hval - C.body[i].size ∧ Hval - C.body[i].size ≤ Tval) := by
  intro hd
  obtain ⟨Y, hy⟩ := C.build_common_history (fun a : Bool × OddIdx => oddCycle a.1 a.2)
    short_valid (fun _ => (odd_mesh _ _).1)
  have tr (b : Bool) (j : OddIdx) : C.Track U_short i (oddCycle b j) (Y i (b, j)) :=
    hy.tracks _ hi.le (b, j)
  have side (b : Bool) := alternate (fun j => Y i (b, j)) (by
    intro j hj
    obtain ⟨ho, _, hr⟩ := (odd_across b hj).spec
    exact C.short_apart hi hd (tr b j) (tr b (cycNext j))
      (by rw [mul_comm]; exact ho.le) (by rw [rho_sub_comm, hr]; linarith))
  obtain ⟨a, b, c, d⟩ := odd_exception
  unfold posCycle at a b
  unfold negCycle at c d
  have ha := C.short_apart hi hd (tr false 0) (tr true 0)
    (by rw [a, c]; norm_num [Qval]) (by
      rw [a, c, rho_eq_abs (by norm_num [Qval])]; norm_num [Qval, qval])
  have hp := C.short_exception hi hd (tr true (cycNext 0)) (tr true 0)
    (by rw [b]; norm_num [Qval]) (by rw [a]; norm_num)
    (by rw [a, b, rho_eq_abs (by norm_num [Qval])]; norm_num [Qval, qval])
    (by rcases side true with h | h; exact .inl h.symm; exact .inr h.symm)
  have hn := C.short_exception hi hd (tr false 0) (tr false (cycNext 0))
    (by rw [c]; norm_num [Qval]) (by rw [d]; norm_num)
    (by rw [c, d, rho_eq_abs (by norm_num [Qval])]; norm_num [Qval, qval]) (side false)
  have he : 2 * (qval - 6) = Hval - 20 := by norm_num [qval, Hval]
  unfold Row.size at hd
  rcases ha with ha | ha <;> rcases hp with hp | hp <;> rcases hn with hn | hn <;> linarith

end TwoRefContext

/-! ### The auxiliary step and its containing interval -/

def tau (a : Row) := a.size - Hval
def k (a : Row) := |tau a|
def W (a : Row) := Hval + k a
def p0 (a : Row) := min (Hval - a.v) (max 0 (a.u - Hval))
def projBit (a : Row) (p : ℝ) := decide (p < p0 a)
def projVal (a : Row) (p : ℝ) := p + a.step (projBit a p)

def projLo (a : Row) := if 0 ≤ tau a then p0 a - a.u else -Hval + a.v
def projHi (a : Row) := if 0 ≤ tau a then p0 a + a.v else Hval - a.u

section Projection
variable {a : Row} {p z : ℝ}

theorem p0_bounds (hd : a.size ≤ Nval) :
    a.u - Hval ≤ p0 a ∧ p0 a ≤ Hval - a.v := by
  unfold Row.size at hd
  exact ⟨le_min (by linarith) (le_max_right _ _), min_le_left _ _⟩

theorem p0_abs (a : Row) : |p0 a| ≤ max (tau a) 0 := by
  have h := le_max_left (tau a) 0
  have h' := le_max_right (tau a) 0
  rw [abs_le, p0]
  unfold tau Row.size at *
  exact ⟨le_min (by linarith [a.hu]) (le_max_of_le_left (by linarith)),
    min_le_of_right_le (max_le h' (by linarith [a.hv]))⟩

theorem p0_zero (ht : tau a < 0) : p0 a = 0 :=
  abs_eq_zero.mp (le_antisymm ((p0_abs a).trans (max_le ht.le le_rfl)) (abs_nonneg _))

theorem projBit_mono (a : Row) : TwoRefContext.NonIncreasing (projBit a) := by
  intro p z h
  simp only [projBit, decide_eq_true_eq]
  exact h.trans_lt

theorem proj_legal (hd : a.size ≤ Nval) (hp : InStrip p) :
    a.Legal p (projBit a p) := by
  obtain ⟨l, r⟩ := p0_bounds hd
  by_cases h : p < p0 a
  · simp only [projBit, decide_eq_true h]; exact (Row.legal_up hp).mpr (h.le.trans r)
  · simp only [projBit, decide_eq_false h]; exact (Row.legal_down hp).mpr (l.trans (le_of_not_gt h))

theorem width_bounds (a : Row) :
    a.size ≤ W a ∧ Nval - a.size ≤ W a ∧ 2 * (Hval + max (tau a) 0) = a.size + W a := by
  unfold W k tau
  rcases le_total 0 (a.size - Hval) with h | h
  · rw [abs_of_nonneg h, max_eq_left h]; constructor <;> [skip; constructor] <;> linarith
  · rw [abs_of_nonpos h, max_eq_right h]; constructor <;> [skip; constructor] <;> linarith

theorem proj_width (a : Row) : projHi a - projLo a = W a := by
  unfold projHi projLo W k
  split
  · rw [abs_of_nonneg ‹_›]; unfold tau Row.size; ring
  · rw [abs_of_neg (lt_of_not_ge ‹_›)]; unfold tau Row.size; ring

theorem proj_contained (hp : InStrip p) (a : Row) :
    projLo a ≤ projVal a p ∧ projVal a p ≤ projHi a := by
  have hb := hp.bounds
  have ha := p0_abs a
  unfold projVal projBit projLo projHi
  split
  next h =>
    rw [max_eq_left h, abs_le] at ha
    unfold tau Row.size at ha h
    by_cases e : p < p0 a
    · rw [decide_eq_true e, Row.step_up]; constructor <;> linarith
    · rw [decide_eq_false e, Row.step_down]; constructor <;> linarith
  next h =>
    rw [p0_zero (lt_of_not_ge h)]
    unfold tau Row.size at h
    by_cases e : p < 0
    · rw [decide_eq_true e, Row.step_up]; constructor <;> linarith
    · rw [decide_eq_false e, Row.step_down]; constructor <;> linarith

theorem proj_distance (a : Row) (hp : InStrip p) (hz : InStrip z) :
    |projVal a p - projVal a z| ≤ W a := by
  rw [abs_le]
  constructor <;> linarith [proj_width a, proj_contained hp a, proj_contained hz a]

theorem proj_cases (a : Row) (hp : InStrip p) (hz : InStrip z) :
    (|projVal a p - projVal a z| = |p - z| ∧ 2 * |p - z| ≤ a.size + W a) ∨
    |projVal a p - projVal a z| = |(|p - z| - a.size)| := by
  have hb := abs_le.mp (p0_abs a)
  have h := hp.bounds
  have h' := hz.bounds
  unfold projVal
  by_cases e : projBit a p = projBit a z
  · left
    rw [e, add_sub_add_right_eq_sub, ← (width_bounds a).2.2]
    refine ⟨rfl, mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (by norm_num)⟩
    unfold projBit at e
    by_cases H : p < p0 a
    · rw [decide_eq_true H, eq_comm, decide_eq_true_eq] at e
      constructor <;> linarith
    · rw [decide_eq_false H, eq_comm, decide_eq_false_iff_not] at e
      constructor <;> linarith
  right
  have hn : projBit a z = (!projBit a p) := by
    cases h₁ : projBit a p <;> cases h₂ : projBit a z <;> simp_all
  rw [hn]
  apply TwoRefContext.inward_distance
  unfold TwoRefContext.Inward projBit at *
  simp only [decide_eq_true_eq]
  split
  · by_contra! hlt
    exact e (by rw [decide_eq_true ‹_›, decide_eq_true (hlt.trans ‹_›)])
  · by_contra! hlt
    exact e (by rw [decide_eq_false ‹_›, decide_eq_false (by linarith : ¬ z < p0 a)])

end Projection

namespace TwoRefContext
variable (C : TwoRefContext) {i : ℕ} {s t : ℝ}

structure FixedFamily where
  Y : ℕ → MeshIdx → ℝ
  hist : C.CommonHistory C.U_main MeshIdx.valR Y

/-- The only choice of a main history, before any marks or subfamilies are selected. -/
def fixedFamily : C.FixedFamily :=
  let h := C.build_common_history MeshIdx.valR C.main_valid (fun j => j.mesh.1)
  ⟨Classical.choose h, Classical.choose_spec h⟩

def fixedY := C.fixedFamily.Y

theorem fixedHist : C.CommonHistory C.U_main MeshIdx.valR C.fixedY := C.fixedFamily.hist

def firstIndex : MeshIdx := ⟨26, by decide⟩

/-- Indexing by real parameters keeps arithmetic on mesh points independent
of the proof of membership. Off the mesh the value is unused. -/
def indexOf (t : ℝ) : MeshIdx := by
  classical
  exact if h : Mesh t then Classical.choose (MeshIdx.mem_iff.mpr h) else firstIndex

theorem index_val (h : Mesh t) : (indexOf t).valR = t := by
  classical
  rw [indexOf, dite_eq_left h]
  exact Classical.choose_spec (MeshIdx.mem_iff.mpr h)

theorem index_odd (pos : Bool) (j : OddIdx) :
    (indexOf (oddCycle pos j)).valR = oddCycle pos j := index_val (odd_mesh pos j)

theorem index_antipode (ht : Mesh t) :
    let a := if 0 < t then t - Qval else t + Qval
    (indexOf a).valR = a := index_val ht.antipode

def height (i : ℕ) (t : ℝ) := C.fixedY i (indexOf t)

theorem height_start (ht : Mesh t) : C.height 0 t = C.w + t := by
  rw [height, C.fixedHist.start, index_val ht]

theorem track (hi : i ≤ C.n) (ht : Mesh t) : C.Track C.U_main i t (C.height i t) := by
  simpa only [height, index_val ht] using C.fixedHist.tracks i hi (indexOf t)

def rule (i : ℕ) (hi : i < C.n) := Classical.choose (C.fixedHist.rules i hi)

theorem rule_spec (hi : i < C.n) :
    C.CommonRule C.U_main i hi MeshIdx.valR (C.fixedY i) (C.rule i hi) :=
  (Classical.choose_spec (C.fixedHist.rules i hi)).1

theorem height_step (hi : i < C.n) (t : ℝ) :
    C.height (i + 1) t = C.height i t + C.body[i].step (C.rule i hi (C.height i t)) :=
  (Classical.choose_spec (C.fixedHist.rules i hi)).2 (indexOf t)

theorem fixed_suffix (hi : i ≤ C.n) (ht : Mesh t) :
    C.Suffix i (C.height i t) (C.height C.n t) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    unfold Suffix n
    rw [List.drop_length]
    exact .nil (C.track le_rfl ht).path.2
  | of_succ i hi ih =>
    unfold Suffix
    rw [List.drop_eq_getElem_cons hi]
    exact Run.cons (C.track hi.le ht).path.2 _ (by rw [← C.height_step hi]; exact ih)

theorem fixed_joint (hi : i ≤ C.n) (hs : Mesh s) (ht : Mesh t) {b : ℝ}
    (h₁ : C.Budget C.U_main s b) (h₂ : C.Budget C.U_main t b) :
    rho (s - t) - (b + 2) < |C.height i s - C.height i t| ∧
    |C.height i s - C.height i t| < Nval - rho (s - t) + (b + 2) := by
  have h := C.joint_separation (b := b) C.main_valid C.fixedHist hi (indexOf s) (indexOf t)
  rw [index_val hs, index_val ht, rho_sub_comm] at h
  exact h h₁ h₂

theorem fixed_main (hi : i ≤ C.n) (hs : Mesh s) (ht : Mesh t) :
    rho (s - t) - 9 < |C.height i s - C.height i t| ∧
    |C.height i s - C.height i t| < Nval - rho (s - t) + 9 := by
  have h := C.fixed_joint hi hs ht (C.main_budget hs.1) (C.main_budget ht.1)
  constructor <;> linarith

def IsMarked (i : ℕ) (hi : i < C.n) : Prop := |C.body[i].size - Hval| ≤ Tval

structure RowMark where
  idx : ℕ
  hi : idx < C.n
  marked : C.IsMarked idx hi

namespace RowMark
variable {C : TwoRefContext} (R : C.RowMark)
abbrev row := C.body[R.idx]'R.hi
abbrev input := C.height R.idx
abbrev output := C.height (R.idx + 1)
def x (t : ℝ) := projVal R.row (R.input t)

theorem size_le : R.row.size ≤ Nval := (C.size_bounds _ R.hi).2
theorem k_le : k R.row ≤ Tval := R.marked
theorem k_nonneg : 0 ≤ k R.row := abs_nonneg _
theorem tau_gt : -20 < tau R.row := by
  have h := abs_le.mp R.marked
  by_contra! he
  apply C.no_short_marked_row R.idx R.hi
  unfold tau row at he
  constructor <;> linarith

theorem controlled (ht : Mesh t) : C.Track C.U_main R.idx t (R.input t) :=
  C.track R.hi.le ht
theorem legal (ht : Mesh t) : R.row.Legal (R.input t) (projBit R.row (R.input t)) :=
  proj_legal R.size_le (R.controlled ht).path.2
theorem prefix_x (ht : Mesh t) : C.Prefix (R.idx + 1) t (R.x t) :=
  C.prefix_step R.hi (R.controlled ht).path (R.legal ht)
theorem distance (hs : Mesh s) (ht : Mesh t) : |R.x s - R.x t| ≤ W R.row :=
  proj_distance _ (R.controlled hs).path.2 (R.controlled ht).path.2

theorem projected_lower (hs : Mesh s) (ht : Mesh t) :
    rho (s - t) - (2 * k R.row + 17) < |R.x s - R.x t| := by
  rw [rho_sub_comm]
  exact C.projection_separation_main R.hi (R.controlled hs) (R.controlled ht)
    (R.legal hs) (R.legal ht)

theorem projected_lower_inner (hs : Mesh s) (ht : Mesh t) (is : InnerMesh s) (it : InnerMesh t) :
    rho (s - t) - (2 * k R.row + 8) < |R.x s - R.x t| := by
  rw [rho_sub_comm]
  exact C.projection_separation_inner R.hi (R.controlled hs) (R.controlled ht)
    is it (R.legal hs) (R.legal ht)

/-- (9), parametrized by the two suffix budgets. -/
theorem opposite (hs : Mesh s) (ht : Mesh t) (ho : s * t ≤ 0) {b : ℝ}
    (h₁ : C.Budget C.U_main s b) (h₂ : C.Budget C.U_main t b) :
    rho (s - t) - (b + 2) < |R.x s - R.x t| ∧ |R.x s - R.x t| < W R.row - rho (s - t) + (b + 2) := by
  have hj := C.fixed_joint R.hi.le hs ht h₁ h₂
  have hb := C.opposite_bridge R.hi C.main_valid (R.controlled ht) (R.controlled hs) h₁ h₂ ho
  rw [abs_sub_comm (R.input t)] at hb
  obtain ⟨hd, hn, _⟩ := width_bounds R.row
  change rho _ - _ < |(|R.input s - R.input t| - R.row.size)| at hb
  change _ < |R.input s - R.input t| ∧ |R.input s - R.input t| < _ at hj
  unfold x
  rcases proj_cases R.row (R.controlled hs).path.2 (R.controlled ht).path.2 with ⟨e, h⟩ | e
  · rw [e]
    refine ⟨hj.1, ?_⟩
    rcases lt_abs.mp hb with hb | hb <;> linarith
  · rw [e]
    exact ⟨hb, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem opposite_main (hs : Mesh s) (ht : Mesh t) (ho : s * t ≤ 0) :
    rho (s - t) - 9 < |R.x s - R.x t| ∧ |R.x s - R.x t| < W R.row - rho (s - t) + 9 := by
  have h := R.opposite hs ht ho (C.main_budget hs.1) (C.main_budget ht.1)
  constructor <;> linarith

theorem opposite_inner (hs : Mesh s) (ht : Mesh t) (ho : s * t ≤ 0)
    (is : InnerMesh s) (it : InnerMesh t) :
    rho (s - t) - 4 < |R.x s - R.x t| ∧ |R.x s - R.x t| < W R.row - rho (s - t) + 4 := by
  have h := R.opposite hs ht ho (C.inner_budget is.2) (C.inner_budget it.2)
  constructor <;> linarith
end RowMark

end TwoRefContext

/-! ### Lifts modulo a variable positive period -/

/-- Congruence in coordinates, with a usable integer witness. -/
def ModW (w x y : ℝ) : Prop := ∃ m : ℤ, x - y = (m : ℝ) * w

namespace ModW
variable {w x y z u v : ℝ}
theorem refl (x : ℝ) : ModW w x x := ⟨0, by simp⟩
theorem symm (h : ModW w x y) : ModW w y x := by
  obtain ⟨m, h⟩ := h
  exact ⟨-m, by rw [Int.cast_neg, neg_mul, ← h]; ring⟩

theorem trans (h : ModW w x y) (h' : ModW w y z) : ModW w x z := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, h'⟩ := h'
  exact ⟨m + n, by rw [Int.cast_add, add_mul, ← h, ← h']; ring⟩

theorem sub (h : ModW w x y) (h' : ModW w u v) : ModW w (x - u) (y - v) := by
  obtain ⟨m, h⟩ := h
  obtain ⟨n, h'⟩ := h'
  exact ⟨m - n, by rw [Int.cast_sub, sub_mul, ← h, ← h']; ring⟩

theorem eq_of_lt (h : ModW w x y) (hd : |x - y| < w) : x = y := by
  have hw := (abs_nonneg _).trans_lt hd
  obtain ⟨m, h⟩ := h
  by_cases hm : m = 0
  · rw [hm, Int.cast_zero, zero_mul] at h
    exact sub_eq_zero.mp h
  have hm' : 1 ≤ |(m : ℝ)| := by
    have he : 1 ≤ |m| := by rw [le_abs]; omega
    exact_mod_cast he
  rw [h, abs_mul, abs_of_pos hw] at hd
  exact False.elim (hd.not_ge (le_mul_of_one_le_left hw.le hm'))

/-- Within a period there is only one possible representative. -/
theorem unwrap {D : ℝ} (h : ModW w x y) (hy : |y| ≤ D) (hd : |x| + D < w) :
    |x| ≤ D := by
  rw [h.eq_of_lt ((abs_sub x y).trans_lt (by linarith))]; exact hy

end ModW

def nearest (w base x : ℝ) := x - (round ((x - base) / w) : ℝ) * w

theorem nearest_mod (w base x : ℝ) : ModW w (nearest w base x) x :=
  ⟨-round ((x - base) / w), by rw [Int.cast_neg, neg_mul]; unfold nearest; ring⟩

theorem nearest_best {w x y base : ℝ} (hw : 0 < w) (h : ModW w x y) :
    |nearest w base x - base| ≤ |y - base| := by
  obtain ⟨m, h⟩ := h
  have e (j : ℤ) : |(x - base) / w - (j : ℝ)| * w = |x - base - (j : ℝ) * w| := by
    rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw, sub_mul, div_mul_cancel₀ _ hw.ne']
  have h' := mul_le_mul_of_nonneg_right (round_le ((x - base) / w) m) hw.le
  rw [e, e, ← h, show x - base - (x - y) = y - base by ring] at h'
  unfold nearest
  rw [sub_right_comm]
  exact h'

def loss (inner : Bool) : ℝ := if inner then 4 else 9
def penalty (inner : Bool) : ℝ := if inner then 8 else 17
def liftErr (a : Row) (inner : Bool) := k a / 2 + loss inner

/-- `Window false` is the entire positive half. `Window true` restricts both
the parameter and its antipode to the inner mesh. -/
def Window (inner : Bool) (s : ℝ) : Prop :=
  Half s ∧ (inner = true → 10 ≤ s ∧ s ≤ Qval - 10)

namespace Window
variable {s t : ℝ} {inner : Bool}

theorem full (h : Half s) : Window false s := ⟨h, by simp⟩
theorem mid (inner : Bool) : Window inner (Qval / 2) :=
  ⟨Half.mid, fun _ => by norm_num [Qval]⟩
theorem bounds (h : Window true s) : InnerMesh s ∧ InnerMesh (s - Qval) := by
  have hb := h.2 rfl
  simp only [InnerMesh, abs_of_pos h.1.pos, abs_of_neg (by linarith : s - Qval < 0)]
  exact ⟨hb, by constructor <;> linarith⟩

theorem dist (hs : Window inner s) (ht : Window inner t) : |s - t| ≤ Qval - 4 := by
  rw [abs_le]; constructor <;> linarith [hs.1.1, ht.1.1]
theorem cross_rho (hs : Window inner s) (ht : Window inner t) :
    rho (s - (t - Qval)) = Qval - |s - t| := by
  have := abs_le.mp (hs.dist ht)
  have h : 0 ≤ s - (t - Qval) := by linarith
  rw [rho_eq_min (by rw [abs_of_nonneg h]; linarith), abs_of_nonneg h]
  rcases le_total t s with e | e
  · rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]; linarith
end Window

namespace TwoRefContext
namespace RowMark
variable {C : TwoRefContext} (R : C.RowMark) {inner : Bool} {s t : ℝ}

theorem width_pos : 0 < W R.row := by unfold W; linarith [R.k_nonneg]

theorem cross_distance (hs : Window inner s) (ht : Window inner t) :
    Qval - |s - t| - loss inner < |R.x s - R.x (t - Qval)| ∧
    |R.x s - R.x (t - Qval)| < W R.row - (Qval - |s - t|) + loss inner := by
  rw [← hs.cross_rho ht]
  have ho := mul_nonpos_of_nonneg_of_nonpos hs.1.pos.le (show t - Qval ≤ 0 by linarith [ht.1.1])
  cases inner
  · exact R.opposite_main hs.1.mesh ht.1.other ho
  · exact R.opposite_inner hs.1.mesh ht.1.other ho hs.bounds.1 ht.bounds.2

def shifted (s : ℝ) := R.x (s - Qval) - W R.row / 2

/-- (10). A short representative of the cross difference. -/
theorem cross_mod (hs : Window inner s) (ht : Window inner t) :
    ∃ z, ModW (W R.row) (R.x s - R.shifted t) z ∧ |z| ≤ |s - t| + liftErr R.row inner := by
  have h := R.cross_distance hs ht
  rcases le_total (R.x s) (R.x (t - Qval)) with e | e
  · refine ⟨_, ModW.refl _, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr e)] at h
    unfold shifted liftErr
    unfold W at h ⊢
    rw [abs_le]; constructor <;> linarith
  · refine ⟨R.x s - R.shifted t - W R.row, ⟨1, by rw [Int.cast_one]; ring⟩, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
    unfold shifted liftErr
    unfold W at h ⊢
    rw [abs_le]; constructor <;> linarith

/-- Midpoints for the two nearest-representative choices. The error
parameter occurs only in the estimates, so restricting the mesh preserves the lifts. -/
def centerG := nearest (W R.row) (R.x (Qval / 2)) (R.shifted (Qval / 2))
def F (s : ℝ) := nearest (W R.row) R.centerG (R.x s)
def G (s : ℝ) := nearest (W R.row) (R.x (Qval / 2)) (R.shifted s)

theorem F_mod (s : ℝ) : ModW (W R.row) (R.F s) (R.x s) := nearest_mod _ _ _
theorem G_mod (s : ℝ) : ModW (W R.row) (R.G s) (R.shifted s) := nearest_mod _ _ _

theorem G_mid (hs : Window inner s) :
    |R.G s - R.x (Qval / 2)| ≤ |s - Qval / 2| + liftErr R.row inner := by
  obtain ⟨z, h, hz⟩ := R.cross_mod (.mid inner) hs
  have he : ModW (W R.row) (R.shifted s) (R.x (Qval / 2) - z) := by
    obtain ⟨m, hm⟩ := h
    exact ⟨-m, by rw [Int.cast_neg, neg_mul, ← hm]; ring⟩
  apply (nearest_best (base := R.x (Qval / 2)) R.width_pos he).trans
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_sub_comm s]
  exact hz

theorem F_mid (hs : Window inner s) :
    |R.F s - R.centerG| ≤ |s - Qval / 2| + liftErr R.row inner := by
  obtain ⟨z, h, hz⟩ := R.cross_mod hs (.mid inner)
  have hm : ModW (W R.row) R.centerG (R.shifted (Qval / 2)) := R.G_mod _
  have he := ((ModW.refl (R.x s)).sub hm).trans h
  obtain ⟨m, he⟩ := he
  have h' : ModW (W R.row) (R.x s) (z + R.centerG) :=
    ⟨m, by rw [← he]; ring⟩
  exact (nearest_best (base := R.centerG) R.width_pos h').trans (by simpa using hz)

theorem F_center : R.F (Qval / 2) = R.x (Qval / 2) := by
  apply (R.F_mod _).eq_of_lt
  have h₁ := R.F_mid (.mid false)
  have h₂ := R.G_mid (.mid false)
  change |R.centerG - R.x (Qval / 2)| ≤ _ at h₂
  simp only [sub_self, abs_zero, zero_add] at h₁ h₂
  apply (abs_sub_le _ R.centerG _).trans_lt
  have he : 2 * liftErr R.row false < W R.row := by
    unfold W liftErr
    change 2 * (k R.row / 2 + 9) < _
    linarith
  linarith

theorem cross_unwrap (hs : Window inner s) (ht : Window inner t)
    (hu : |R.F s - R.G t| + (|s - t| + liftErr R.row inner) < W R.row) :
    |R.F s - R.G t| ≤ |s - t| + liftErr R.row inner := by
  obtain ⟨z, h, hz⟩ := R.cross_mod hs ht
  exact (((R.F_mod s).sub (R.G_mod t)).trans h).unwrap hz hu

theorem nearby (hs : Window inner s) (ht : Window inner t) (h : |s - t| ≤ Qval / 2) :
    |R.F s - R.G t| ≤ |s - t| + liftErr R.row inner := by
  have a := R.F_mid hs
  have b := R.G_mid ht
  have c : |R.centerG - R.x (Qval / 2)| ≤ liftErr R.row inner := by
    simpa [centerG, G] using R.G_mid (.mid inner)
  have e := abs_sub_le (R.F s) R.centerG (R.G t)
  have f := abs_sub_le R.centerG (R.x (Qval / 2)) (R.G t)
  rw [abs_sub_comm (R.x _) (R.G t)] at f
  have ds : |s - Qval / 2| ≤ Qval / 2 := abs_le.mpr (by constructor <;> linarith [hs.1.1])
  have dt : |t - Qval / 2| ≤ Qval / 2 := abs_le.mpr (by constructor <;> linarith [ht.1.1])
  have hl : loss inner ≤ 9 := by cases inner <;> norm_num [loss]
  apply R.cross_unwrap hs ht
  unfold liftErr W at *
  linarith [R.k_le]

theorem paired (hs : Window inner s) : |R.F s - R.G s| ≤ liftErr R.row inner := by
  simpa using R.nearby hs hs (by simp [Qval]; norm_num)

private theorem far_mid (hs : Half s) (ht : Half t) (h : ¬ |s - t| ≤ Qval / 2) :
    |s - Qval / 2| + |t - Qval / 2| = |s - t| := by
  have a := hs.1
  have b := ht.1
  rcases lt_abs.mp (lt_of_not_ge h) with e | e
  · rw [abs_of_pos (by linarith), abs_of_neg (by linarith), abs_of_pos (by linarith)]; ring
  · rw [abs_of_neg (by linarith), abs_of_pos (by linarith), abs_of_neg (by linarith)]; ring

theorem F_bound (hs : Window inner s) (ht : Window inner t) :
    |R.F s - R.F t| ≤ |s - t| + 2 * liftErr R.row inner := by
  by_cases h : |s - t| ≤ Qval / 2
  · have e := abs_sub_le (R.F s) (R.G t) (R.F t)
    rw [abs_sub_comm (R.G t)] at e
    linarith [R.nearby hs ht h, R.paired ht]
  · have e := abs_sub_le (R.F s) R.centerG (R.F t)
    rw [abs_sub_comm R.centerG] at e
    linarith [R.F_mid hs, R.F_mid ht, far_mid hs.1 ht.1 h]

theorem G_bound (hs : Window inner s) (ht : Window inner t) :
    |R.G s - R.G t| ≤ |s - t| + 2 * liftErr R.row inner := by
  by_cases h : |s - t| ≤ Qval / 2
  · have e := abs_sub_le (R.G s) (R.F s) (R.G t)
    rw [abs_sub_comm (R.G s) (R.F s)] at e
    linarith [R.nearby hs ht h, R.paired hs]
  · have e := abs_sub_le (R.G s) (R.x (Qval / 2)) (R.G t)
    rw [abs_sub_comm (R.x _)] at e
    linarith [R.G_mid hs, R.G_mid ht, far_mid hs.1 ht.1 h]

theorem FG_bound (hs : Window inner s) (ht : Window inner t) :
    |R.F s - R.G t| ≤ |s - t| + 3 * liftErr R.row inner := by
  linarith [abs_sub_le (R.F s) (R.F t) (R.G t), R.F_bound hs ht, R.paired ht]

/-- One Boolean selects the lift on which a span is witnessed. -/
def lift (first : Bool) : ℝ → ℝ := if first then R.F else R.G
def inc (first : Bool) (s t : ℝ) := R.lift first t - R.lift first s
def span (inner : Bool) (s t : ℝ) := t - s - 2 * k R.row - penalty inner

theorem lift_bound (first : Bool) (hs : Window inner s) (ht : Window inner t) :
    |R.lift first s - R.lift first t| ≤ |s - t| + 2 * liftErr R.row inner := by
  cases first
  · exact R.G_bound hs ht
  · exact R.F_bound hs ht

theorem lift_near (a b : Bool) (hs : Window inner s) (ht : Window inner t)
    (h : |s - t| ≤ Qval / 2) :
    |R.lift a s - R.lift b t| ≤ |s - t| + 2 * liftErr R.row inner := by
  have hb := (abs_nonneg _).trans (R.paired hs)
  by_cases e : a = b
  · subst b; exact R.lift_bound a hs ht
  cases a <;> cases b <;> try contradiction
  · change |R.G s - R.F t| ≤ _
    rw [abs_sub_comm, abs_sub_comm s]
    linarith [R.nearby ht hs (by rwa [abs_sub_comm])]
  · change |R.F s - R.G t| ≤ _
    linarith [R.nearby hs ht h]

/-- (11) and the width of (8) exclude both second translates, even
before assuming that the lifted span is small. -/
theorem increment_translate {x y : ℝ} (first : Bool)
    (hs : Window inner s) (ht : Window inner t) (hd : |x - y| ≤ W R.row)
    (hm : ModW (W R.row) (R.inc first s t) (x - y)) :
    ∃ m : ℤ, -1 ≤ m ∧ m ≤ 1 ∧ R.inc first s t - (x - y) = (m : ℝ) * W R.row := by
  obtain ⟨m, e⟩ := hm
  have hi : |R.inc first s t| < W R.row := by
    have h := R.lift_bound first ht hs
    have hl : loss inner ≤ 9 := by cases inner <;> norm_num [loss]
    unfold liftErr at h
    unfold inc W
    linarith [ht.dist hs]
  have hb : |(m : ℝ)| < 2 := by
    apply lt_of_mul_lt_mul_right _ R.width_pos.le
    rw [← abs_of_pos R.width_pos, ← abs_mul, abs_of_pos R.width_pos, ← e]
    linarith [abs_sub (R.inc first s t) (x - y)]
  have h' : |m| < 2 := by exact_mod_cast hb
  rw [abs_lt] at h'
  exact ⟨m, by omega, by omega, e⟩

private theorem wrapped {x y : ℝ} (first : Bool)
    (hs : Window inner s) (ht : Window inner t) (hd : |x - y| ≤ W R.row)
    (hm : ModW (W R.row) (R.inc first s t) (x - y))
    (hl : R.span inner s t < |x - y|) (hu : |R.inc first s t| < R.span inner s t) :
    W R.row - R.span inner s t < |x - y| := by
  obtain ⟨m, l, u, e⟩ := R.increment_translate first hs ht hd hm
  have h := abs_lt.mp hu
  rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with h' | h' | h'
  · rw [h', Int.cast_neg, Int.cast_one, neg_one_mul] at e
    linarith [le_abs_self (x - y)]
  · rw [h', Int.cast_zero, zero_mul, sub_eq_zero] at e
    rw [e] at hu; linarith
  · rw [h', Int.cast_one, one_mul] at e
    linarith [neg_le_abs (x - y)]

theorem lower (hs : Window inner s) (ht : Window inner t) (hst : s < t) :
    R.span inner s t < |R.x t - R.x s| ∧
    R.span inner s t < |R.x (t - Qval) - R.x (s - Qval)| := by
  have h : rho (t - s) = t - s :=
    (rho_eq_abs (by linarith [ht.dist hs])).trans (abs_of_pos (sub_pos.mpr hst))
  have h' : rho (t - Qval - (s - Qval)) = t - s := by rwa [sub_sub_sub_cancel_right]
  unfold span
  cases inner
  · have a := R.projected_lower ht.1.mesh hs.1.mesh
    have b := R.projected_lower ht.1.other hs.1.other
    rw [h] at a; rw [h'] at b
    change _ - (17 : ℝ) < _ ∧ _ - (17 : ℝ) < _
    constructor <;> linarith
  · have a := R.projected_lower_inner ht.1.mesh hs.1.mesh ht.bounds.1 hs.bounds.1
    have b := R.projected_lower_inner ht.1.other hs.1.other ht.bounds.2 hs.bounds.2
    rw [h] at a; rw [h'] at b
    change _ - (8 : ℝ) < _ ∧ _ - (8 : ℝ) < _
    constructor <;> linarith

theorem antipodal (hs : Window inner s) :
    Qval - loss inner < |R.x s - R.x (s - Qval)| ∧
    |R.x s - R.x (s - Qval)| < W R.row - Qval + loss inner := by
  simpa using R.cross_distance hs hs

/-- Endpoint span, in fact also valid when the lower bound is nonpositive. -/
theorem endpoint_span (hs : Window inner s) (ht : Window inner t) (hst : s < t) :
    R.span inner s t ≤ max |R.F t - R.F s| |R.G t - R.G s| := by
  by_contra! hn
  obtain ⟨hf, hg⟩ := max_lt_iff.mp hn
  obtain ⟨lf, lg⟩ := R.lower hs ht hst
  have ha := R.wrapped true hs ht (R.distance ht.1.mesh hs.1.mesh)
    ((R.F_mod t).sub (R.F_mod s)) lf hf
  have hb := R.wrapped false hs ht (R.distance ht.1.other hs.1.other)
    (by
      have h := (R.G_mod t).sub (R.G_mod s)
      unfold shifted at h
      rw [sub_sub_sub_cancel_right] at h
      exact h) lg hg
  have hle : R.span inner s t ≤ Qval - loss inner := by
    have e : loss inner ≤ penalty inner := by cases inner <;> norm_num [loss, penalty]
    unfold span
    linarith [ht.dist hs, le_abs_self (t - s), R.k_nonneg]
  obtain ⟨h₁, h₂⟩ := R.antipodal hs
  have h₃ := (R.antipodal ht).2
  have d₁ := abs_le.mp (R.distance ht.1.mesh hs.1.other)
  have d₂ := abs_le.mp (R.distance hs.1.mesh ht.1.other)
  rw [abs_lt] at h₂ h₃
  rcases lt_abs.mp ha with ha | ha <;> rcases lt_abs.mp hb with hb | hb <;>
    rcases lt_abs.mp h₁ with h₁ | h₁ <;> linarith

theorem some_span (hs : Window inner s) (ht : Window inner t) (hst : s < t) :
    ∃ first : Bool, R.span inner s t ≤ |R.inc first s t| := by
  rcases le_max_iff.mp (R.endpoint_span hs ht hst) with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

def markSign : ℝ := if R.F 2 < R.F (Qval - 2) then 1 else -1

theorem sign_cases : R.markSign = 1 ∨ R.markSign = -1 := by unfold markSign; split <;> simp

theorem sign_margin : 331 ≤ R.span false 2 (Qval - 2) - 2 * liftErr R.row false := by
  unfold span liftErr
  norm_num [penalty, loss]
  linarith [R.k_le]

theorem outer_sign :
    (R.markSign = 1 ∧ 331 ≤ R.F (Qval - 2) - R.F 2 ∧ 331 ≤ R.G (Qval - 2) - R.G 2) ∨
    (R.markSign = -1 ∧ R.F (Qval - 2) - R.F 2 ≤ -331 ∧ R.G (Qval - 2) - R.G 2 ≤ -331) := by
  have h := R.endpoint_span (.full .left) (.full .right) (by norm_num [Qval])
  have h₀ := abs_le.mp (R.paired (.full .left))
  have h₁ := abs_le.mp (R.paired (.full .right))
  have h₂ := R.sign_margin
  unfold markSign
  split
  · left
    refine ⟨rfl, ?_⟩
    rcases le_max_iff.mp h with h | h <;> rcases le_abs.mp h with h | h <;>
      constructor <;> linarith
  · right
    refine ⟨rfl, ?_⟩
    rcases le_max_iff.mp h with h | h <;> rcases le_abs.mp h with h | h <;>
      constructor <;> linarith

theorem outer_margin (a : Bool) : 331 ≤ R.markSign * R.inc a 2 (Qval - 2) := by
  rcases R.outer_sign with ⟨e, h, g⟩ | ⟨e, h, g⟩ <;>
    cases a <;> simp only [e, inc, lift, Bool.false_eq_true, ite_true, ite_false,
      one_mul, neg_one_mul] <;> linarith

theorem span_compare (a b : Bool) (hs : Half s) (ht : Half t)
    (hd : s + (Qval - t) ≤ Dval) :
    |R.inc a 2 (Qval - 2) - R.inc b s t| ≤ Dval + 4 * liftErr R.row false := by
  unfold Dval at hd ⊢
  have h₀ := hs.1
  have h₁ := ht.1
  have l := R.lift_near a b (.full .left) (.full hs)
    (abs_le.mpr (by constructor <;> linarith))
  have r := R.lift_near a b (.full .right) (.full ht)
    (abs_le.mpr (by constructor <;> linarith))
  rw [abs_of_nonpos (by linarith : 2 - s ≤ 0), abs_le] at l
  rw [abs_of_nonneg (by linarith : 0 ≤ Qval - 2 - t), abs_le] at r
  have he : (-(2 - s) + 2 * liftErr R.row false) + (Qval - 2 - t + 2 * liftErr R.row false) ≤
      4000 / 13 + 4 * liftErr R.row false := by linarith
  unfold inc
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (abs_le.mpr r) (abs_le.mpr l)).trans
    (by rw [add_comm]; exact he))

theorem inner_sign (b : Bool) (hs : Window true s) (ht : Window true t)
    (hd : s + (Qval - t) ≤ Dval) (hm : R.span true s t ≤ |R.inc b s t|) :
    R.span true s t ≤ R.markSign * R.inc b s t := by
  unfold Dval at hd
  obtain ⟨a, ha⟩ := R.some_span (.full .left) (.full .right) (by norm_num [Qval])
  have e : Dval + 4 * liftErr R.row false < R.span false 2 (Qval - 2) + R.span true s t := by
    unfold liftErr span Dval
    norm_num [loss, penalty]
    linarith [R.k_le]
  have h := abs_le.mp (R.span_compare a b hs.1 ht.1 hd)
  have h' := R.outer_margin a
  rcases R.sign_cases with hσ | hσ
  · rw [hσ, one_mul] at h' ⊢
    rw [abs_of_pos (by linarith)] at ha
    rcases le_abs.mp hm with hm | hm <;> linarith
  · rw [hσ, neg_one_mul] at h' ⊢
    rw [abs_of_neg (by linarith)] at ha
    rcases le_abs.mp hm with hm | hm <;> linarith

theorem inner_span (hs : Window true s) (ht : Window true t) (hd : s + (Qval - t) ≤ Dval) :
    ∃ b, R.span true s t ≤ R.markSign * R.inc b s t := by
  obtain ⟨b, hb⟩ := R.some_span hs ht (by unfold Dval at hd; linarith)
  exact ⟨b, R.inner_sign b hs ht hd hb⟩

/-- The mate of a witnessing increment has the same strict sign. -/
theorem inner_same_sign (a : Bool) (hs : Window true s) (ht : Window true t)
    (hd : s + (Qval - t) ≤ Dval) : 0 < R.markSign * R.inc a s t := by
  obtain ⟨b, hb⟩ := R.inner_span hs ht hd
  have h : 2 * liftErr R.row true < R.span true s t := by
    unfold span liftErr
    unfold Dval at hd
    change 2 * (k R.row / 2 + 4) < t - s - 2 * k R.row - 8
    linarith [R.k_le]
  have l := abs_le.mp (R.paired hs)
  have r := abs_le.mp (R.paired ht)
  rcases R.sign_cases with e | e <;> rw [e] at hb ⊢ <;>
    cases a <;> cases b <;> simp only [inc, lift, ite_true, ite_false, Bool.false_eq_true,
      one_mul, neg_one_mul] at hb ⊢ <;> linarith

theorem inner_endpoints : ∃ b, Qval - 20 - 2 * k R.row - 8 ≤ R.markSign * R.inc b 10 (Qval - 10) := by
  have l : Window true 10 := ⟨⟨by norm_num [Qval], by simpa using OnMesh.int 10⟩,
    by norm_num [Qval]⟩
  have r : Window true (Qval - 10) := ⟨⟨by norm_num [Qval], mesh_Q.sub l.1.2⟩,
    by norm_num [Qval]⟩
  obtain ⟨b, hb⟩ := R.inner_span l r (by norm_num [Qval, Dval])
  refine ⟨b, ?_⟩
  unfold span at hb
  norm_num [penalty, Qval] at hb ⊢
  linarith

def V (t : ℝ) := if 0 < t then R.F t else R.G (t + Qval) - R.markSign * W R.row / 2

/-- Value at the extended parameter `t + m * Hval`, with mesh representative `t`. -/
def VPeriod (t : ℝ) (m : ℤ) := R.V t + (m : ℝ) * R.markSign * W R.row

theorem V_pos (hs : Half s) : R.V s = R.F s := by rw [V, ite_eq_left hs.pos]

theorem V_neg (hs : Half s) :
    R.V (s - Qval) = R.G s - R.markSign * W R.row / 2 := by
  rw [V, ite_eq_right (by linarith [hs.1] : ¬ 0 < s - Qval), sub_add_cancel]

theorem V_mod (t : ℝ) : ModW (W R.row) (R.V t) (R.x t) := by
  unfold V
  split
  · exact R.F_mod _
  · obtain ⟨m, hm⟩ := R.G_mod (t + Qval)
    rw [shifted, add_sub_cancel_right] at hm
    rcases R.sign_cases with h | h
    · exact ⟨m - 1, by rw [h, Int.cast_sub, Int.cast_one, sub_mul, ← hm]; ring⟩
    · exact ⟨m, by rw [h, ← hm]; ring⟩

theorem VPeriod_mod (t : ℝ) (m : ℤ) :
    ModW (W R.row) (R.VPeriod t m) (R.x t) := by
  apply ModW.trans _ (R.V_mod t)
  rcases R.sign_cases with he | he
  · exact ⟨m, by rw [VPeriod, he]; ring⟩
  · exact ⟨-m, by rw [VPeriod, he, Int.cast_neg]; ring⟩

/-- This formula is independent of the presentation of an extended label. -/
theorem VPeriod_eq (hs : Mesh s) (ht : Mesh t) {m n : ℤ}
    (h : s + (m : ℝ) * Hval = t + (n : ℝ) * Hval) : R.VPeriod s m = R.VPeriod t n := by
  have he : ModW Hval s t := ⟨n - m, by rw [Int.cast_sub, sub_mul]; linarith⟩
  have e := he.eq_of_lt (by linarith [abs_sub s t, hs.1.2, ht.1.2])
  subst t
  have hm : (m : ℝ) = n := by linarith
  rw [VPeriod, VPeriod, hm]

theorem VPeriod_succ (t : ℝ) (m : ℤ) :
    R.VPeriod t (m + 1) = R.VPeriod t m + R.markSign * W R.row := by
  simp only [VPeriod, Int.cast_add, Int.cast_one]; ring
end RowMark

/-! ### Consecutive marks, including the two vertex marks -/

variable (C : TwoRefContext)

inductive Mark where
  | init
  | row (idx : ℕ) (hi : idx < C.n) (hm : C.IsMarked idx hi)
  | final

namespace Mark
variable {C : TwoRefContext}

def sign : C.Mark → ℝ
  | .init => 1
  | .row i hi hm => (RowMark.mk (C := C) i hi hm).markSign
  | .final => -1

def before : C.Mark → ℕ
  | .init => 0
  | .row i _ _ => i
  | .final => C.n

def after : C.Mark → ℕ
  | .init => 0
  | .row i _ _ => i + 1
  | .final => C.n

def width : C.Mark → ℝ
  | .init | .final => Hval
  | .row i hi _ => W C.body[i]

def projection : C.Mark → ℝ → ℝ
  | .init => fun t => C.w + t
  | .row i hi hm => (RowMark.mk (C := C) i hi hm).x
  | .final => C.height C.n

def liftAt : C.Mark → ℝ → ℝ
  | .init => fun t => C.w + t
  | .row i hi hm => (RowMark.mk (C := C) i hi hm).V
  | .final => fun t => -t

theorem before_le (m : C.Mark) : m.before ≤ C.n := by
  cases m with
  | init => exact Nat.zero_le _
  | row _ hi _ => exact hi.le
  | final => exact le_rfl

theorem after_le (m : C.Mark) : m.after ≤ C.n := by
  cases m with
  | init => exact Nat.zero_le _
  | row _ hi _ => exact hi
  | final => exact le_rfl

theorem prefix_projection (m : C.Mark) {t : ℝ} (ht : Mesh t) :
    C.Prefix m.after t (m.projection t) := by
  cases m with
  | init => exact Run.nil (C.start_mem ht.1)
  | row i hi hm => exact (RowMark.mk (C := C) i hi hm).prefix_x ht
  | final => exact (C.track le_rfl ht).path
end Mark

def Unmarked (lo stop : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < stop → ∀ hj : j < C.n, Tval < |C.body[j].size - Hval|

structure BlockContext where
  entMark : C.Mark
  exitMark : C.Mark
  ent_pos : entMark.sign = 1
  exit_neg : exitMark.sign = -1
  ordered : entMark.after ≤ exitMark.before
  unmarked : C.Unmarked entMark.after exitMark.before

namespace BlockContext
variable {C : TwoRefContext} (B : C.BlockContext)
abbrev entVertex := B.entMark.after
abbrev exitVertex := B.exitMark.before
def blockRows := (C.body.take B.exitVertex).drop B.entVertex
theorem ent_le : B.entVertex ≤ C.n := B.entMark.after_le
theorem exit_le : B.exitVertex ≤ C.n := B.exitMark.before_le
theorem rows_length : B.blockRows.length = B.exitVertex - B.entVertex := by
  simp only [blockRows, List.length_drop, List.length_take, min_eq_left B.exit_le]
theorem rows_unmarked (a : Row) (ha : a ∈ B.blockRows) : Tval < |a.size - Hval| := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have hl := B.ordered
  change B.entVertex ≤ B.exitVertex at hl
  have he := B.exit_le
  have h := hj
  rw [B.rows_length] at h
  simp only [blockRows, List.getElem_drop, List.getElem_take]
  exact B.unmarked (B.entVertex + j) (Nat.le_add_right _ _)
    (show B.entVertex + j < B.exitVertex by omega) (by omega)

theorem split_body : C.body = C.body.take B.entVertex ++ B.blockRows ++
    C.body.drop B.exitVertex := by
  unfold blockRows
  have h := List.take_append_drop B.entVertex (C.body.take B.exitVertex)
  rw [List.take_take, min_eq_left (show B.entVertex ≤ B.exitVertex from B.ordered)] at h
  rw [h, List.take_append_drop]

theorem entrance : B.entMark = .init ∨ ∃ i hi hm, B.entMark = .row i hi hm := by
  have h := B.ent_pos
  cases e : B.entMark with
  | init => exact .inl rfl
  | row i hi hm => exact .inr ⟨_, _, _, rfl⟩
  | final => rw [e] at h; norm_num [Mark.sign] at h

theorem entrance_mod (t : ℝ) :
    ModW B.entMark.width (B.entMark.liftAt t) (B.entMark.projection t) := by
  rcases B.entrance with h | ⟨i, hi, hm, h⟩ <;> rw [h]
  · exact ModW.refl _
  · exact (RowMark.mk (C := C) i hi hm).V_mod t

theorem entrance_width : Hval ≤ B.entMark.width ∧ B.entMark.width ≤ Hval + Tval := by
  rcases B.entrance with h | ⟨i, hi, hm, h⟩ <;> rw [h]
  · exact ⟨le_rfl, by change Hval ≤ _; linarith⟩
  · let R : C.RowMark := ⟨i, hi, hm⟩
    exact ⟨le_add_of_nonneg_right R.k_nonneg, add_le_add le_rfl R.k_le⟩

theorem entrance_distance {s t : ℝ} (hs : Mesh s) (ht : Mesh t) :
    |B.entMark.projection s - B.entMark.projection t| ≤ B.entMark.width := by
  rcases B.entrance with h | ⟨i, hi, hm, h⟩ <;> rw [h]
  · simp only [Mark.projection, Mark.width, add_sub_add_left_eq_sub]
    exact hs.1.dist ht.1
  · exact (RowMark.mk (C := C) i hi hm).distance hs ht

theorem exit : B.exitMark = .final ∨ ∃ i hi hm, B.exitMark = .row i hi hm := by
  have h := B.exit_neg
  cases e : B.exitMark with
  | final => exact .inl rfl
  | row i hi hm => exact .inr ⟨_, _, _, rfl⟩
  | init => rw [e] at h; norm_num [Mark.sign] at h
end BlockContext

theorem exists_block : Nonempty C.BlockContext := by
  suffices scan : ∀ j, j ≤ C.n → ∀ m : C.Mark, m.sign = 1 → m.after ≤ j →
      C.Unmarked m.after j → Nonempty C.BlockContext from
    scan 0 (Nat.zero_le _) .init rfl le_rfl (by intro j _ hj; omega)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro m hm hl h
    exact ⟨m,.final, hm, rfl, hl, h⟩
  | of_succ j hj ih =>
    intro m hm hl h
    by_cases he : C.IsMarked j hj
    · rcases (RowMark.mk (C := C) j hj he).sign_cases with e | e
      · exact ih (.row j hj he) e le_rfl (by intro i h₁ h₂; change j + 1 ≤ i at h₁; omega)
      · exact ⟨m,.row j hj he, hm, e, hl, h⟩
    apply ih m hm (by omega)
    intro i ha hb hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl | hb'
    · exact lt_of_not_ge he
    · exact h _ ha hb' hi

/-! ### Counting on any unmarked interval -/
end TwoRefContext

def countBit (a : Row) (b : Bool) : ℝ := if Hval < a.size ∧ b then 1 else 0
abbrev above (p z : ℝ) := Cuts.ind p z

section Crossing
variable {a : Row} {p z : ℝ} {b c : Bool}

private theorem small_cross (hd : a.size ≤ 2 * hStar)
    (h : hStar < |p - z|) (h' : hStar < |p + a.step b - (z + a.step c)|) :
    above (p + a.step b) (z + a.step c) - above p z = countBit a b - countBit a c := by
  have hs : ¬ Hval < a.size := by linarith
  have he : p + a.step b > z + a.step c ↔ p > z := by
    have ha (x : Bool) : -a.u ≤ a.step x ∧ a.step x ≤ a.v := by
      cases x <;> simp only [Row.step_down, Row.step_up] <;>
        constructor <;> linarith [a.hu, a.hv]
    have hb := ha b
    have hc := ha c
    unfold Row.size at hd
    constructor <;> intro he <;> rcases lt_abs.mp h with h | h <;>
      rcases lt_abs.mp h' with h' | h' <;> linarith
  simp only [above, Cuts.ind, he, sub_self, countBit, hs, false_and, ite_false]

private theorem big_cross (hd : Hval < a.size)
    (h : hStar < |p - z|) (h' : hStar < |p + a.step b - (z + a.step c)|)
    (hu : b = true → c = false → p - z ≤ hStar ∧ -hStar ≤ p + a.v - (z - a.u))
    (hdn : b = false → c = true → -hStar ≤ p - z ∧ p - a.u - (z + a.v) ≤ hStar) :
    above (p + a.step b) (z + a.step c) - above p z = countBit a b - countBit a c := by
  by_cases e : b = c
  · subst c; simp [above, Cuts.ind]
  cases b <;> cases c <;> try contradiction
  · have hb := hdn rfl rfl
    simp only [Row.step_down, Row.step_up] at h' ⊢
    have hl : z < p := by rcases lt_abs.mp h with h | h <;> linarith
    have hr : p + -a.u < z + a.v := by rcases lt_abs.mp h' with h | h <;> linarith
    simp [above, Cuts.ind, countBit, hd, hl, hr.not_gt]
  · have hb := hu rfl rfl
    simp only [Row.step_down, Row.step_up] at h' ⊢
    have hl : p < z := by rcases lt_abs.mp h with h | h <;> linarith
    have hr : z + -a.u < p + a.v := by rcases lt_abs.mp h' with h | h <;> linarith
    simp [above, Cuts.ind, countBit, hd, hl.not_gt, hr]

theorem forward_cross (hd : Tval < |a.size - Hval|)
    (h : hStar < |p - z|) (h' : hStar < |p + a.step b - (z + a.step c)|)
    (hu : |p - z| < Nval - hStar) (hm : ∃ f, TwoRefContext.NonIncreasing f ∧ b=f p ∧ c=f z) :
    above (p + a.step b) (z + a.step c) - above p z = countBit a b - countBit a c := by
  rcases lt_abs.mp hd with hd | hd
  · obtain ⟨f, hf, rfl, rfl⟩ := hm
    apply big_cross (by linarith) h h'
    all_goals
      intro hb hc
      rw [abs_lt] at hu
      unfold Row.size at hd
    · have e : p ≤ z := by
        by_contra! hn
        exact Bool.noConfusion (hc.symm.trans (hf hn.le hb))
      constructor <;> linarith
    · have e : z ≤ p := by
        by_contra! hn
        exact Bool.noConfusion (hb.symm.trans (hf hn.le hc))
      constructor <;> linarith
  · exact small_cross (by linarith) h h'

theorem greedy_cross (hd : Tval < |a.size - Hval|)
    (hp : InStrip p) (hz : InStrip (z + a.step c))
    (hf : Cuts.Allows a.mid p b) (hg : Cuts.Allows (-a.mid) (z + a.step c) (!c))
    (h : hStar < |p - z|) (h' : hStar < |p + a.step b - (z + a.step c)|) :
    above (p + a.step b) (z + a.step c) - above p z = countBit a b - countBit a c := by
  rcases lt_abs.mp hd with hd | hd
  · apply big_cross (by linarith) h h' <;> intro hb hc <;> subst b c <;>
      have h₁ := hp.bounds <;> have h₂ := hz.bounds <;>
      simp only [Cuts.Allows, Row.mid, Bool.not_true, Bool.not_false, Row.step_down,
        Row.step_up, Bool.false_eq_true, ite_true, ite_false, Row.size] at hf hg h₂ hd <;>
      constructor <;> linarith
  · exact small_cross (by linarith) h h'

end Crossing

namespace TwoRefContext
variable (C : TwoRefContext) {lo stop : ℕ} {X Y : ℕ → ℝ} {f g : ℕ → Bool}

def countTo (f : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | j + 1 => countTo f j + if hj : j < C.n then countBit C.body[j] (f j) else 0

def K (f : ℕ → Bool) (lo stop : ℕ) := C.countTo f stop - C.countTo f lo

theorem count_slice (ho : lo ≤ stop) (hs : stop ≤ C.n)
    (h : ∀ j, lo ≤ j → j < stop → ∀ hj : j < C.n,
      above (X (j + 1)) (Y (j + 1)) - above (X j) (Y j) =
        countBit C.body[j] (f j) - countBit C.body[j] (g j)) :
    above (X stop) (Y stop) - above (X lo) (Y lo) = C.K f lo stop - C.K g lo stop := by
  unfold K
  induction stop, ho using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hj' : j < C.n := hs
    simp only [countTo, dite_eq_left hj']
    linarith [ih (by omega) (fun i hl hu => h i hl (by omega)), h j hj (by omega) hs]

def Moves (lo stop : ℕ) (X : ℕ → ℝ) (f : ℕ → Bool) : Prop :=
  ∀ j, lo ≤ j → j < stop → ∀ hj : j < C.n, X (j + 1) = X j + C.body[j].step (f j)

/-- (12) for a common forward rule on the half-open slice [lo, stop). -/
theorem count_forward (ho : lo ≤ stop) (hs : stop ≤ C.n) (hd : C.Unmarked lo stop)
    (hx : C.Moves lo stop X f) (hy : C.Moves lo stop Y g)
    (hm : ∀ j, lo ≤ j → j < stop → ∃ r, NonIncreasing r ∧ f j = r (X j) ∧ g j = r (Y j))
    (gap : ∀ j, lo ≤ j → j ≤ stop → hStar < |X j - Y j| ∧ |X j - Y j| < Nval - hStar) :
    above (X stop) (Y stop) - above (X lo) (Y lo) = C.K f lo stop - C.K g lo stop := by
  apply C.count_slice ho hs
  intro j l u hj
  have h := gap j l u.le
  have h' := (gap (j + 1) (by omega) u).1
  rw [hx _ l u hj, hy _ l u hj] at h' ⊢
  exact forward_cross (hd _ l u hj) h.1 h' h.2 (hm _ l u)

/-- (12) for greedy paths from opposite ends. Both ties are allowed. -/
theorem count_greedy (ho : lo ≤ stop) (hs : stop ≤ C.n) (hd : C.Unmarked lo stop)
    (hx : C.Moves lo stop X f) (hy : C.Moves lo stop Y g)
    (hf : ∀ j, lo ≤ j → j < stop → ∀ hj : j < C.n,
      InStrip (X j) ∧ Cuts.Allows C.body[j].mid (X j) (f j))
    (hg : ∀ j, lo ≤ j → j < stop → ∀ hj : j < C.n,
      InStrip (Y (j + 1)) ∧ Cuts.Allows (-C.body[j].mid) (Y (j + 1)) (!(g j)))
    (gap : ∀ j, lo ≤ j → j ≤ stop → hStar < |X j - Y j|) :
    above (X stop) (Y stop) - above (X lo) (Y lo) = C.K f lo stop - C.K g lo stop := by
  apply C.count_slice ho hs
  intro j l u hj
  have h := gap (j + 1) (by omega) u
  have a := hf _ l u hj
  have b := hg _ l u hj
  rw [hy _ l u hj] at b h ⊢
  rw [hx _ l u hj] at h ⊢
  exact greedy_cross (hd _ l u hj) a.1 b.1 a.2 b.2 (gap j l u.le) h

end TwoRefContext
end C95
