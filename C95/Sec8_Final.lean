module

public import C95.Sec7_AdjEdges

/-! §8. The two cuts, the extra mesh point, and a single backward walk
for the final pair of edges. -/
@[expose] public section
noncomputable section

namespace C95
namespace TwoRefContext
variable {C : TwoRefContext} {B : C.BlockContext}

namespace ExitData
variable (D : ExitData B)

theorem cut_equation :
    D.kEdge 12 - D.kEdge 25 = 1 - (1-D.flag 13)*(1-D.flag 0) -
      (1-D.flag 12)*(1-D.flag 25) := by
  have h := D.paired 12
  change D.kEdge 12 - D.kEdge 25 = D.Fstar 13 - D.Fstar 12 at h
  rw [D.Fstar_neg 13 (by decide), D.Fstar_pos 12 (by decide)] at h
  exact h

theorem zero_nonjump (h : D.a 12 = 0) : D.flag 12 = D.flag 13 ∧ D.kEdge 12 = D.flag 12 := by
  obtain ⟨he,hh⟩ := D.nonjump_local 12 (by decide) h
  have hk : D.kEdge 12 = D.code 13 false - D.code 12 false := hh false
  simp only [code, show (13 : EvenIdx).val < 13 ↔ False by decide,
    show (12 : EvenIdx).val < 13 from by decide, Bool.false_eq_true, ite_true, ite_false] at hk
  exact ⟨he,by omega⟩

theorem cut_cases :
    D.kEdge 25 = 1-D.flag 0-D.flag 25 ∨
    (D.flag 12 = D.flag 13 ∧ D.kEdge 12 = D.flag 12) := by
  by_cases h : D.a 12 = 0
  · exact .inr (D.zero_nonjump h)
  · exact .inl (D.other_nonjump (D.no_two_jumps 12 h))

/-! ### The all-outer test -/

private theorem sharp_cuts (ha : D.o 0 = true) (hp : D.o 12 = true)
    (hn : D.o 13 = true) (hb : D.o 25 = true) :
    |D.z 25 - (Qval+D.theta)| ≤ (if (-1 : ℝ) = D.gamma then 273 else 373) ∧
    |D.z 0 - (-Qval+D.theta-Dval)| ≤ (if (1 : ℝ) = D.gamma then 273 else 373) := by
  have h₁ := D.sharper_outer_pair 12 hp hb false
    (by rw [sgn_pos (D.pos_B 12 (by decide))]; rfl)
  have h₂ := D.sharper_outer_pair 13 hn ha true
    (by rw [sgn_neg (D.neg_B 13 (by decide)), neg_neg]; rfl)
  have h₃ : |D.beta 25 - (|D.Bval 25|)| ≤ (if (-1 : ℝ) = D.gamma then 273 else 373) :=
    h₁.1.trans h₁.2
  have h₄ : |D.beta 0 - (|D.Bval 0|)| ≤ (if (1 : ℝ) = D.gamma then 273 else 373) :=
    h₂.1.trans h₂.2
  have hz := (D.outer 25 hb).1
  have hw := (D.outer 0 ha).1
  rw [sgn_neg (D.neg_B 25 (by decide)), neg_one_mul] at hz
  rw [sgn_pos (D.pos_B 0 (by decide)), one_mul] at hw
  rw [abs_of_neg (D.neg_B 25 (by decide)), show D.Bval 25 = -Qval+D.theta from
    D.grid.cuts.2.2.2, abs_le] at h₃
  rw [abs_of_pos (D.pos_B 0 (by decide)), show D.Bval 0 = Qval+D.theta-Dval from
    D.grid.cuts.1, abs_le] at h₄
  rw [abs_le, abs_le]
  constructor <;> constructor <;> linarith

def center := D.theta - Dval/2 + 25 * D.gamma

theorem insert_point : ∃ r t, |r-D.center| ≤ 11 ∧ |r| ≤ 50 ∧
    TestAt D.inv.Cphase t (antiLabel t) r := by
  have hc : |D.center| ≤ 39 := by
    unfold center Dval
    rw [abs_le]
    rcases D.inv.gamma_cases with e | e <;>
      unfold gamma <;> rw [e] <;> constructor <;> linarith [D.grid.lo,D.grid.hi]
  obtain ⟨r,t,h,ht⟩ := test_near D.inv.Cphase D.center (by linarith)
  exact ⟨r,t,h,by linarith [abs_sub_abs_le_abs_sub r D.center],ht⟩

private theorem insert_losses {r u : ℝ} (hc : |r-D.center| ≤ 11) (hr : |r| ≤ 50)
    (ha : D.o 0 = true) (hp : D.o 12 = true) (hn : D.o 13 = true) (hb : D.o 25 = true) :
    D.inv.lam u true + |D.z 25 - yTest r true| ≤ 439+Dval/2+11 ∧
    D.inv.lam u false + |D.z 0 - yTest r false| ≤ 439+Dval/2+11 := by
  obtain ⟨h₁,h₂⟩ := D.sharp_cuts ha hp hn hb
  have h₃ : D.inv.lam u true ≤ if (1 : ℝ) = D.gamma then 91 else 141 := by
    split
    next h => simp [ExitInversion.lam, dir, show 1 = D.inv.gamma from h, ellGVal]
    · exact (D.inv.lam_bounds u true).2
  have h₄ : D.inv.lam u false ≤ if (-1 : ℝ) = D.gamma then 91 else 141 := by
    split
    next h => simp [ExitInversion.lam, dir, show -1 = D.inv.gamma from h, ellGVal]
    · exact (D.inv.lam_bounds u false).2
  have hl : 142 ≤ D.theta := D.grid.lo
  have hu : D.theta ≤ 164 := D.grid.hi
  simp only [abs_le, center, Dval] at hc hr h₁ h₂
  simp only [yTest, Bool.false_eq_true, ite_true, ite_false, Dval, ← le_sub_iff_add_le', abs_le]
  rcases show D.gamma = 1 ∨ D.gamma = -1 from D.inv.gamma_cases with e | e <;>
    norm_num [e] at hc h₁ h₂ h₃ h₄ <;>
    constructor <;> constructor <;> linarith

private theorem star_between {r t : ℝ} (ht : TestAt D.inv.Cphase t (antiLabel t) r)
    (hr : |r| ≤ 50) (ha : D.o 0 = true) (hp : D.o 12 = true)
    (hn : D.o 13 = true) (hb : D.o 25 = true)
    (hz : D.z 0 < (B.trackPath t).z) (hw : (B.trackPath t).z < D.z 25) :
    gtI (B.trackPath t).z (yTest r false) = 1 ∧ gtI (B.trackPath t).z (yTest r true) = 0 := by
  obtain ⟨h₁,h₂⟩ := D.sharp_cuts ha hp hn hb
  have he : |D.z 25 - (Qval+D.theta)| ≤ 373 :=
    h₁.trans (by split <;> norm_num)
  have hf : |D.z 0 - (-Qval+D.theta-Dval)| ≤ 373 :=
    h₂.trans (by split <;> norm_num)
  have hl := D.inv.end_gap ht false
  have hu := D.inv.end_gap ht true
  have h₃ := (D.inv.lam_bounds (antiLabel t) false).2
  have h₄ := (D.inv.lam_bounds (antiLabel t) true).2
  have ht₁ : 142 ≤ D.theta := D.grid.lo
  have ht₂ : D.theta ≤ 164 := D.grid.hi
  unfold Dval at hf
  rw [abs_le] at he hf hr
  simp only [yTest, Bool.false_eq_true, ite_true, ite_false] at hl hu ⊢
  simp [gtI]
  constructor
  · rcases lt_abs.mp hl with h|h <;> linarith
  · rcases lt_abs.mp hu with h|h <;> linarith

end ExitData

/-- A zero contribution together with changes 1 and 0, in either order,
forces a drop on an arbitrary inner subedge. -/
theorem ExitInversion.subedge_drop (E : ExitInversion B) {s t u v p q : ℝ}
    (hs : TestAt E.Cphase s u p) (ht : TestAt E.Cphase t v q)
    (h : Arc s t (p-q)) (hd : p-q ≤ Dval) (hk : B.charge s t = 0)
    (b : Bool)
    (hc : gtI (B.trackPath t).z (yTest q b) - gtI (B.trackPath s).z (yTest p b) = 1)
    (ho : gtI (B.trackPath t).z (yTest q (!b)) - gtI (B.trackPath s).z (yTest p (!b)) = 0) :
    B.turn s t = -1 := by
  obtain ⟨hm,hl,hr⟩ := midpoint_bounds hs.bound ht.bound hd (by linarith [h.pos])
  have hD : 0 < Dval := by norm_num [Dval]
  have h₁ := E.near_edge h hd hs ht b hm (by linarith) (by linarith)
  have h₂ := E.near_edge h hd hs ht (!b) hm (by linarith) (by linarith)
  rw [hc] at h₁
  rw [ho] at h₂
  omega

namespace ExitData
variable (D : ExitData B)


/-- Two forward comparisons at the extra point, then two independent
applications of the local backward tests on the subdivided cut. -/
theorem all_outer (ha : D.o 0 = true) (hp : D.o 12 = true)
    (hn : D.o 13 = true) (hb : D.o 25 = true) : D.kEdge 12 ≠ 0 := by
  intro hk
  obtain ⟨r,t,hc,hr,ht⟩ := D.insert_point
  have hl : D.Bval 12 = D.theta := D.grid.cuts.2.1
  have hu : D.Bval 13 = D.theta-Dval := D.grid.cuts.2.2.1
  have h₁ : D.Bval 13 < r ∧ r < D.Bval 12 := by
    rw [hl, hu]; unfold Dval; constructor <;>
      linarith [abs_le.mp hr, D.grid.lo, D.grid.hi]
  have h₂ : D.Bval 12-r ≤ Dval := by linarith
  have h₃ : r-D.Bval 13 ≤ Dval := by linarith
  have he : (D.Bval 12-r)+(r-D.Bval 13) = Dval := by linarith
  have hD : Dval < Qval := by norm_num [Dval,Qval]
  have hL := Arc.of_tests (D.test 12) ht rfl (by linarith) (by linarith)
  have hR := Arc.of_tests ht (D.test 13) rfl (by linarith) (by linarith)
  have hA : Arc (D.t 12) (D.t 13) ((D.Bval 12-r)+(r-D.Bval 13)) := by
    rw [he]; exact D.arc 12
  obtain ⟨_,hat,hkt⟩ := B.subdivide hL hR hA
  change D.a 12 = _ at hat
  change D.kEdge 12 = _ at hkt
  obtain ⟨h₄,h₅⟩ := D.insert_losses (u := antiLabel t) hc hr ha hp hn hb
  have loss : 439+Dval/2+11 = 605-15/13 := by norm_num [Dval]
  have hc' : 439+Dval/2+11 < Tval/2 := by rw [loss]; norm_num [Tval]
  obtain ⟨hgb,hcb⟩ := D.inv.forward_comparison ht true (D.mesh 25) (h₄.trans hc'.le)
  obtain ⟨_,hca⟩ := D.inv.forward_comparison ht false (D.mesh 0) (h₅.trans hc'.le)
  have kl := B.fixed_charge hL h₂ (D.mesh 25) (D.inner 25) (.inl (D.test 12).dist)
    (D.antipodal_comparison 12).2 hcb
  have kr := B.fixed_charge hR h₃ (D.mesh 0) (D.inner 0) (.inr (D.test 13).dist)
    hca (D.antipodal_comparison 13).2
  have hf : D.flag 0 = 1 ∧ D.flag 12 = 1 ∧ D.flag 13 = 1 ∧ D.flag 25 = 1 :=
    by simp [flag, bitI, ha, hp, hn, hb]
  have fp : gtI (D.z 12) (D.z 25) = 0 := by
    have hh := D.Fstar_pos 12 (by decide)
    change gtI (D.z 12) (D.z 25) = (1-D.flag 12)*(1-D.flag 25) at hh
    simpa only [hf.2.1, sub_self, zero_mul] using hh
  have fn : gtI (D.z 13) (D.z 0) = 1 := by
    have hh := D.Fstar_neg 13 (by decide)
    change gtI (D.z 13) (D.z 0) = 1-(1-D.flag 13)*(1-D.flag 0) at hh
    simpa only [hf.2.2.1, sub_self, zero_mul, sub_zero] using hh
  change B.charge (D.t 12) t = gtI (B.trackPath t).z (D.z 25) - gtI (D.z 12) (D.z 25) at kl
  change B.charge t (D.t 13) = gtI (D.z 13) (D.z 0) - gtI (B.trackPath t).z (D.z 0) at kr
  rw [fp] at kl
  rw [fn] at kr
  have h₆ := gtI_range (B.trackPath t).z (D.z 25)
  have h₇ := gtI_range (B.trackPath t).z (D.z 0)
  have hk₁ : B.charge (D.t 12) t = 0 := by omega
  have hk₂ : B.charge t (D.t 13) = 0 := by omega
  have ha' : D.z 0 < (B.trackPath t).z := by
    have hh : gtI (B.trackPath t).z (D.z 0) = 1 := by omega
    simpa [gtI] using hh
  have hb' : (B.trackPath t).z < D.z 25 := by
    have hh : gtI (B.trackPath t).z (D.z 25) = 0 := by omega
    have hu' : (B.trackPath t).z ≤ D.z 25 := by simpa [gtI] using hh
    have hn' : hStar < |(B.trackPath t).z - D.z 25| := (hgb _ le_rfl).1
    rcases lt_abs.mp hn' with hh|hh <;> linarith
  obtain ⟨gl,gr⟩ := D.star_between ht hr ha hp hn hb ha' hb'
  have gp (b : Bool) : gtI (B.trackPath (D.t 12)).z (yTest (D.Bval 12) b) = 0 := by
    rw [show (B.trackPath (D.t 12)).z = D.z 12 from rfl, D.own_indicator]
    cases b <;> simp [code, hf.2.1]
  have gn (b : Bool) : gtI (B.trackPath (D.t 13)).z (yTest (D.Bval 13) b) = 1 := by
    rw [show (B.trackPath (D.t 13)).z = D.z 13 from rfl, D.own_indicator]
    cases b <;> simp [code, hf.2.2.1]
  have dl := D.inv.subedge_drop (D.test 12) ht hL h₂ hk₁ false
    (by rw [gl, gp]; decide) (by rw [gp]; exact sub_eq_zero.mpr gr)
  have dr := D.inv.subedge_drop ht (D.test 13) hR h₃ hk₂ true
    (by rw [gn, gr]; decide) (by rw [gn]; exact sub_eq_zero.mpr gl.symm)
  have := D.a_bounds 12
  omega


/-! ### Partner flags and the cut table -/

theorem constant_on (i j : EvenIdx) (hij : i.val ≤ j.val)
    (h : ∀ k : EvenIdx, i.val ≤ k.val → k.val < j.val → ¬ D.Strong k) :
    D.flag i = D.flag j := by
  generalize he : j.val-i.val = n
  induction n generalizing i with
  | zero =>
    rw [show i = j from Fin.ext (by omega)]
  | succ n ih =>
    have hi : i.val < 25 := by omega
    have hn := next_val i hi
    have hc : D.flag i = D.flag (i+1) := by
      by_contra hh
      exact h i le_rfl (by omega) (D.flag_strong i hi hh)
    exact hc.trans (ih _ (by omega) (fun k hk hk' => h k (by omega) hk') (by omega))

/-- l and r are the partner flags at changes on the positive and
negative open halves, respectively. -/
def Interior (l r : ℤ) :=
  (∀ i : EvenIdx, i.val < 12 →
    D.kEdge i = (D.flag i - D.flag (i+1))*(1-l)) ∧
  (∀ i : EvenIdx, 13 ≤ i.val → i.val < 25 →
    D.kEdge i = (D.flag (i+1) - D.flag i)*(1-r))

theorem interior_of_partners {l r : ℤ}
    (hp : ∀ i : EvenIdx, i.val < 12 → D.Strong i → D.flag (i+13) = l)
    (hn : ∀ i : EvenIdx, 13 ≤ i.val → i.val < 25 → D.Strong i → D.flag (i+13) = r) :
    D.Interior l r := by
  constructor
  · intro i hi
    rw [D.interior_pos i hi, Delta]
    by_cases h : D.flag i = D.flag (i+1)
    · simp [h]
    rw [← hp i hi (D.flag_strong i (by omega) h)]
    cases e : D.o (i+13) <;> simp [flag, bitI, e]
  · intro i hi hj
    rw [D.interior_neg i hi hj, Delta]
    by_cases h : D.flag i = D.flag (i+1)
    · simp [h]
    rw [← hn i hi hj (D.flag_strong i hj h)]
    cases e : D.o (i+13) <;> simp [flag, bitI, e]

theorem total_formula {l r : ℤ} (h : D.Interior l r) :
    (D.flag 0 - D.flag 12)*(1-l) + (D.flag 25 - D.flag 13)*(1-r) +
      D.kEdge 12 + D.kEdge 25 = -1 := by
  let f (i : EvenIdx) := if i.val < 13 then -(D.flag i*(1-l)) else D.flag i*(1-r)
  have he (i : EvenIdx) : D.kEdge i = Delta f i +
      (if i = 12 then D.kEdge 12 - Delta f 12 else 0) +
      (if i = 25 then D.kEdge 25 - Delta f 25 else 0) := by
    by_cases hi : i = 12
    · subst i; simp
    by_cases hj : i = 25
    · subst i; simp
    rw [ite_eq_right hi, ite_eq_right hj, add_zero, add_zero]
    have hu : i.val < 25 := by
      have : i.val ≠ 25 := fun he => hj (Fin.ext he)
      omega
    have hc : i.val ≠ 12 := fun he => hi (Fin.ext he)
    unfold Delta f
    rw [next_val i hu]
    rcases show i.val < 12 ∨ 13 ≤ i.val by omega with hp|hn
    · rw [h.1 i hp, ite_eq_left (by omega), ite_eq_left (by omega)]
      ring
    · rw [h.2 i hn hu, ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
  have ht := (Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)).symm.trans D.sum_k
  simp only [Finset.sum_add_distrib, sum_Delta, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, zero_add] at ht
  change D.kEdge 12 - (f 13 - f 12) + (D.kEdge 25 - (f 0 - f 25)) = -1 at ht
  norm_num [f,EvenIdx,Fin.val_ofNat] at ht
  linarith

theorem avoid_partners {l n : ℕ} (hn : n ≤ 7) (hc : D.Covers l n) (ha : l+n ≤ 25) :
    D.Interior (D.flag 25) (D.flag 0) := by
  apply D.interior_of_partners
  · intro i hi hs
    apply D.constant_on _ _ (by change (i+13).val ≤ 25; omega)
    intro k hk _ hsk
    have h₁ := hc i hs
    have h₂ := hc k hsk
    rw [Fin.val_add, show (13 : EvenIdx).val = 13 from rfl] at hk
    omega
  · intro i hi _ hs
    symm
    apply D.constant_on _ _ (Nat.zero_le _)
    intro k _ hk hsk
    have h₁ := hc i hs
    have h₂ := hc k hsk
    rw [Fin.val_add, show (13 : EvenIdx).val = 13 from rfl] at hk
    omega

theorem wrap_partners {l n : ℕ} (hl : l < 26) (hn : n ≤ 7)
    (hc : D.Covers l n) (ha : 26 ≤ l+n) :
    D.flag 12 = D.flag 13 ∧ D.Interior (D.flag 12) (D.flag 12) := by
  have he (i : EvenIdx) (hi : D.Strong i) : i.val ≤ 5 ∨ 19 ≤ i.val := by
    have := hc i hi
    omega
  have h (i : EvenIdx) (hi : 6 ≤ i.val) (hj : i.val ≤ 19) : D.flag i = D.flag 12 := by
    rcases le_total i.val (12 : EvenIdx).val with hp|hp
    · apply D.constant_on _ _ hp
      intro k h₁ h₂ hk
      have := he k hk
      change k.val < 12 at h₂
      omega
    · symm
      apply D.constant_on _ _ hp
      intro k h₁ h₂ hk
      have := he k hk
      change 12 ≤ k.val at h₁
      omega
  refine ⟨(h 13 (by decide) (by decide)).symm, D.interior_of_partners ?_ ?_⟩
  · intro i hi hs
    have := he i hs
    apply h <;> rw [Fin.val_add, show (13 : EvenIdx).val = 13 from rfl] <;> omega
  · intro i hi _ hs
    have := he i hs
    apply h <;> rw [Fin.val_add, show (13 : EvenIdx).val = 13 from rfl] <;> omega

theorem all_flags (ha : D.flag 0 = 1) (hp : D.flag 12 = 1)
    (hn : D.flag 13 = 1) (hb : D.flag 25 = 1) : D.kEdge 12 ≠ 0 := by
  simp [flag,bitI] at ha hp hn hb
  exact D.all_outer ha hp hn hb

private theorem wrap_table {a p n b x y : ℤ}
    (ha : a = 0 ∨ a = 1) (hp : p = 0 ∨ p = 1) (hb : b = 0 ∨ b = 1) (hc : p = n)
    (ht : (a-p)*(1-p) + (b-n)*(1-p) + x + y = -1)
    (he : x-y = 1-(1-n)*(1-a)-(1-p)*(1-b))
    (hj : y = 1-a-b ∨ (p = n ∧ x = p))
    (ho : a = 1 → p = 1 → n = 1 → b = 1 → x ≠ 0) : False := by
  subst n
  rcases ha with rfl|rfl <;> rcases hp with rfl|rfl <;> rcases hb with rfl|rfl <;>
    norm_num at ht he hj ho <;> omega

private theorem avoid_table {a p n b x y : ℤ}
    (ha : a = 0 ∨ a = 1) (hp : p = 0 ∨ p = 1) (hn : n = 0 ∨ n = 1) (hb : b = 0 ∨ b = 1)
    (ht : (a-p)*(1-b) + (b-n)*(1-a) + x + y = -1)
    (he : x-y = 1-(1-n)*(1-a)-(1-p)*(1-b))
    (hj : y = 1-a-b ∨ (p = n ∧ x = p))
    (ho : a = 1 → p = 1 → n = 1 → b = 1 → x ≠ 0) :
    (a = 1 ∧ b = 1 ∧ x = 0 ∧ (p = 0 ∨ n = 0)) ∨
    (a = 0 ∧ b = 0 ∧ x = 1 ∧ p = 1 ∧ n = 1) := by
  rcases ha with rfl|rfl <;> rcases hp with rfl|rfl <;>
    rcases hn with rfl|rfl <;> rcases hb with rfl|rfl <;>
    norm_num at ht he hj ho ⊢ <;> omega

/-- The run has flag c, central for 0 and outer for 1. -/
structure Residual (c : ℤ) : Prop where
  binary : c = 0 ∨ c = 1
  first : D.flag 0 = 1-c
  last : D.flag 25 = 1-c
  cut : D.kEdge 12 = c
  touches : D.flag 12 = c ∨ D.flag 13 = c
  outer : c = 1 → D.flag 12 = 1 ∧ D.flag 13 = 1
  edges : D.Interior (1-c) (1-c)
  close : ∀ i j : EvenIdx, D.Strong i → D.Strong j → j.val ≤ i.val+6

theorem residual : ∃ c : ℤ, D.Residual c := by
  obtain ⟨l,n,hl,hn,hc,_⟩ := D.grid_arc
  rcases le_or_gt 26 (l+n) with hw|hw
  · obtain ⟨he,hi⟩ := D.wrap_partners hl hn hc hw
    exact (wrap_table (D.flag_cases 0) (D.flag_cases 12) (D.flag_cases 25) he
      (D.total_formula hi) D.cut_equation D.cut_cases D.all_flags).elim
  · have hi := D.avoid_partners hn hc (by omega)
    have hclose (i j : EvenIdx) (h₁ : D.Strong i) (h₂ : D.Strong j) : j.val ≤ i.val+6 := by
      have := hc i h₁
      have := hc j h₂
      omega
    rcases avoid_table (D.flag_cases 0) (D.flag_cases 12) (D.flag_cases 13) (D.flag_cases 25)
        (D.total_formula hi) D.cut_equation D.cut_cases D.all_flags with
        ⟨ha,hb,hk,ht⟩ | ⟨ha,hb,hk,hp,hq⟩
    · rw [ha,hb] at hi
      exact ⟨0, .inl rfl, ha, hb, hk, ht, by intro h; omega, hi, hclose⟩
    · rw [ha,hb] at hi
      exact ⟨1, .inr rfl, ha, hb, hk, .inl hp, fun _ => ⟨hp,hq⟩, hi, hclose⟩


/-! ### Maximal runs and their two boundary drops -/

structure Run (c : ℤ) (i j : EvenIdx) : Prop where
  left : i.val ≤ 12
  right : 12 ≤ j.val
  ordered : i.val < j.val
  stop : j.val < 25
  before : D.flag i = 1-c
  after : D.flag (j+1) = 1-c
  inside : ∀ k : EvenIdx, i.val < k.val → k.val ≤ j.val → D.flag k = c

variable {c : ℤ} {i j : EvenIdx}

theorem maximal_run (h : D.Residual c) : ∃ i j, D.Run c i j := by
  classical
  have hb := h.binary
  have hl : ∃ n : ℕ, ∃ i : EvenIdx, i.val + n = 12 ∧ D.flag i = 1-c :=
    ⟨12,0,rfl,h.first⟩
  have hr : ∃ n : ℕ, ∃ k : EvenIdx, 13 ≤ k.val ∧ k.val = n ∧ D.flag k = 1-c :=
    ⟨25,25,by decide,rfl,h.last⟩
  obtain ⟨i,hi,fi⟩ := Nat.find_spec hl
  obtain ⟨k,hk,he,fk⟩ := Nat.find_spec hr
  let j : EvenIdx := ⟨k.val-1, by omega⟩
  have hj : j.val+1 = k.val := by change k.val-1+1 = _; omega
  have hej : j+1 = k := Fin.ext ((next_val j (by omega)).trans hj)
  have hij : i.val < j.val := by
    by_contra hn
    have h₁ : i = 12 := Fin.ext (show i.val = 12 by omega)
    have h₂ : k = 13 := Fin.ext (show k.val = 13 by omega)
    rw [h₁] at fi
    rw [h₂] at fk
    have := h.touches
    omega
  refine ⟨i,j,by omega,by omega,hij,by omega,fi,by rwa [hej],?_⟩
  intro m hm hn
  by_contra hmc
  have hf : D.flag m = 1-c := by have := D.flag_cases m; omega
  rcases le_or_gt m.val 12 with hp|hp
  · have h₁ := Nat.find_min' hl (m := 12-m.val) ⟨m,by omega,hf⟩
    omega
  · have h₁ := Nat.find_min' hr (m := m.val) ⟨m,hp,rfl,hf⟩
    omega

/-- b selects the test without a straddle. The other straddle is -1. -/
structure Drop (i : EvenIdx) : Prop where
  strong : D.Strong i
  down : D.a i = -1
  tests : ∃ b : Bool, D.kEdge i = D.changeI i b - 1 ∧ D.kEdge i = D.changeI i (!b)

theorem drop_tests (h : D.Drop i) :
    ∃ b : Bool, ∀ p : ℝ, |p| ≤ Qval → |p-D.Bval i| ≤ 3*Dval/2 →
      |p-D.Bval (i+1)| ≤ 3*Dval/2 → D.bTest i p b = 0 ∧ D.bTest i p (!b) = -1 := by
  obtain ⟨_,ha,b,h₁,h₂⟩ := h
  refine ⟨b,fun p hp hl hr => ?_⟩
  have := (D.local_identity i b hp hl hr).1
  have := (D.local_identity i (!b) hp hl hr).1
  omega

private theorem drop_of_tests (hi : i.val < 25) (hf : D.flag i ≠ D.flag (i+1))
    (b : Bool) (h₁ : D.kEdge i = D.changeI i b - 1) (h₂ : D.kEdge i = D.changeI i (!b)) :
    D.Drop i := by
  have := (D.local_rules i hi b).1
  exact ⟨D.flag_strong i hi hf, by omega, b, h₁,h₂⟩

theorem entering_drop (h : D.Residual c) (hr : D.Run c i j) : D.Drop i := by
  have hi := hr.left
  have hf := hr.before
  have hj := hr.inside (i+1) (by rw [next_val i (by omega)]; omega)
    (by rw [next_val i (by omega)]; have := hr.ordered; omega)
  have hb := h.binary
  have hne : D.flag i ≠ D.flag (i+1) := by omega
  have hl : i.val < 25 := by omega
  rcases lt_or_eq_of_le hi with hp|hp
  · have hk := h.edges.1 i hp
    have hu : (i+1).val < 13 := by rw [next_val i hl]; omega
    have ht : i.val < 13 := by omega
    rcases hb with rfl|rfl
    · apply D.drop_of_tests hl hne false <;>
        norm_num [changeI, code, ht, hu, hf, hj] at hk ⊢ <;> omega
    · apply D.drop_of_tests hl hne true <;>
        norm_num [changeI, code, ht, hu, hf, hj] at hk ⊢ <;> omega
  · have he : i = 12 := Fin.ext hp
    subst i
    have hc : c = 0 := by have := h.outer; omega
    have hk := h.cut
    change D.flag 13 = c at hj
    rw [hc] at hf hj hk
    apply D.drop_of_tests hl hne false <;>
      norm_num [changeI, code, hf, hj, EvenIdx, Fin.val_ofNat] <;> omega

theorem leaving_drop (h : D.Residual c) (hr : D.Run c i j) : D.Drop j := by
  have hj := hr.right
  have hf := hr.after
  have hi := hr.inside j hr.ordered le_rfl
  have hb := h.binary
  have hne : D.flag j ≠ D.flag (j+1) := by omega
  have hl := hr.stop
  rcases lt_or_eq_of_le hj with hp|hp
  · have hk := h.edges.2 j hp hl
    have hu : ¬ (j+1).val < 13 := by rw [next_val j hl]; omega
    have ht : ¬ j.val < 13 := by omega
    rcases hb with rfl|rfl
    · apply D.drop_of_tests hl hne true <;>
        norm_num [changeI, code, ht, hu, hf, hi] at hk ⊢ <;> omega
    · apply D.drop_of_tests hl hne false <;>
        norm_num [changeI, code, ht, hu, hf, hi] at hk ⊢ <;> omega
  · have he : j = 12 := Fin.ext hp.symm
    subst j
    change D.flag 13 = 1-c at hf
    have hc : c = 0 := by have := h.outer; omega
    have hk := h.cut
    rw [hc] at hf hi hk
    apply D.drop_of_tests hl hne true <;>
      norm_num [changeI, code, hi, hf, EvenIdx, Fin.val_ofNat] <;> omega

/-- Between the two boundaries the two end changes both equal the
contribution. This includes the zero cut of the outer run. -/
theorem run_change (h : D.Residual c) (hr : D.Run c i j)
    (m : EvenIdx) (hl : i.val < m.val) (hu : m.val < j.val) (b : Bool) :
    D.kEdge m = D.changeI m b := by
  have hm : m.val < 25 := by omega
  have he := next_val m hm
  have hf := hr.inside m hl hu.le
  have hg := hr.inside (m+1) (by omega) (by omega)
  rcases lt_trichotomy m.val 12 with hp | hp | hp
  · rw [h.edges.1 m hp]
    simp [changeI,code,show m.val < 13 by omega,show (m+1).val < 13 by omega,hf,hg]
  · have he' : m = 12 := Fin.ext hp
    subst m
    change D.flag 13 = c at hg
    rw [h.cut]
    cases b <;> norm_num [changeI,code,hf,hg,EvenIdx,Fin.val_ofNat]
  · rw [h.edges.2 m hp hm]
    simp [changeI,code,show ¬m.val < 13 by omega,show ¬(m+1).val < 13 by omega,hf,hg]


/-! ### The whole arc from one drop through the other -/

def atStep (i : EvenIdx) (m : ℕ) : EvenIdx := ⟨(i.val + m) % 26, Nat.mod_lt _ (by decide)⟩

theorem step_val {m : ℕ} (h : i.val+m ≤ 25) : (atStep i m).val = i.val+m :=
  Nat.mod_eq_of_lt (by omega)

theorem step_zero (i : EvenIdx) : atStep i 0 = i :=
  Fin.ext (step_val (by omega : i.val+0 ≤ 25))

theorem step_succ {m : ℕ} (h : i.val+(m+1) ≤ 25) :
    atStep i (m+1) = atStep i m + 1 := by
  have hv := step_val (by omega : i.val+m ≤ 25)
  apply Fin.ext
  rw [step_val h, next_val _ (by omega), hv, Nat.add_assoc]

theorem step_arc {n : ℕ} (hn : 0 < n) (hl : n ≤ 7) (hu : i.val+n ≤ 25) :
    Arc (D.t i) (D.t (atStep i n)) (n*Dval) := by
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : (n : ℝ) ≤ 7 := by exact_mod_cast hl
  apply Arc.of_tests (D.test i) (D.test (atStep i n))
  · rw [D.B_diff, step_val hu, Nat.cast_add, add_sub_cancel_left]
  · unfold Dval; linarith
  · unfold Dval; linarith

theorem arc_sum {n : ℕ} (hn : 0 < n) (hl : n ≤ 7) (hu : i.val+n ≤ 25) :
    ∑ m ∈ Finset.range n, D.r (atStep i m) = B.inc (D.t i) (D.t (atStep i n)) ∧
    ∑ m ∈ Finset.range n, D.a (atStep i m) = B.turn (D.t i) (D.t (atStep i n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have he := step_succ hu
    rw [Finset.sum_range_succ, Finset.sum_range_succ, he]
    by_cases hz : n = 0
    · subst n; simp only [Finset.range_zero,Finset.sum_empty,step_zero,zero_add]; exact ⟨rfl,rfl⟩
    obtain ⟨er,ea⟩ := ih (by omega) (by omega) (by omega)
    have ha := D.step_arc (by omega : 0 < n) (by omega) (by omega : i.val+n ≤ 25)
    have hb := D.step_arc hn hl hu
    rw [he, Nat.cast_succ, add_mul, one_mul] at hb
    obtain ⟨hr,ht,_⟩ := B.subdivide ha (D.arc (atStep i n)) hb
    rw [er,ea,hr,ht]
    exact ⟨rfl,rfl⟩

theorem arc_sum_bound {n : ℕ} (hn : 0 < n) (hl : n ≤ 7) (hu : i.val+n ≤ 25) :
    (∑ m ∈ Finset.range n, D.r (atStep i m)) ≤
      AStar + 2*Dval + 5*(B.entMark.width-Hval) + 65 ∧
    AStar + 2*Dval + 5*(B.entMark.width-Hval) + 65 < B.entMark.width := by
  rw [(D.arc_sum hn hl hu).1]
  have h₁ := B.long_inc (D.step_arc hn hl hu)
  have h₂ : (n : ℝ) ≤ 7 := by exact_mod_cast hl
  unfold Dval at h₁ ⊢
  constructor <;> linarith [B.entrance_width]

theorem turn_sum_lower {n : ℕ} (hn : 0 < n) (hl : n ≤ 7) (hu : i.val+n ≤ 25) :
    -1 ≤ ∑ m ∈ Finset.range n, D.a (atStep i m) := by
  obtain ⟨h₁,h₂⟩ := D.arc_sum hn hl hu
  obtain ⟨h₃,h₄⟩ := D.arc_sum_bound hn hl hu
  have hr := h₃.trans_lt h₄
  rw [h₁] at hr
  rw [h₂]
  have hw : 0 < B.entMark.width := by linarith [B.entrance_width]
  have hx := (abs_le.mp (B.entrance_distance (D.mesh (atStep i n)) (D.mesh i))).1
  rw [B.inc_eq] at hx
  have hh : (-2 : ℝ) < (B.turn (D.t i) (D.t (atStep i n)) : ℝ) := by
    apply lt_of_mul_lt_mul_left _ hw.le
    linarith
  have hi : -2 < B.turn (D.t i) (D.t (atStep i n)) := by exact_mod_cast hh
  omega

theorem intervening (hi : D.a i = -1) (hj : D.a j = -1)
    (ho : i.val < j.val) (hl : j.val ≤ i.val + 6) (hu : j.val < 25) :
    ∃ m : EvenIdx, i.val < m.val ∧ m.val < j.val ∧ D.a m = 1 := by
  let n := j.val-i.val
  have he : i.val+n = j.val := by unfold n; omega
  have hn : 0 < n := by omega
  have ht : atStep i n = j := Fin.ext ((step_val (by omega : i.val+n ≤ 25)).trans he)
  have hh := D.turn_sum_lower (by omega : 0 < n+1) (by omega) (by omega : i.val+(n+1) ≤ 25)
  rw [Finset.sum_range_succ, ht, hj] at hh
  by_contra! h
  have ha (m : ℕ) (hm : m ∈ Finset.range n) :
      D.a (atStep i m) ≤ if m = 0 then -1 else 0 := by
    split
    next e => rw [e, step_zero, hi]
    next e =>
      have hm' := Finset.mem_range.mp hm
      have hv := step_val (by omega : i.val+m ≤ 25)
      have h₁ := h (atStep i m) (by omega) (by omega)
      have h₂ := D.a_bounds (atStep i m)
      omega
  have aux (q : ℕ) (hq : q ≤ n) :
      (∑ m ∈ Finset.range q, D.a (atStep i m)) ≤
        ∑ m ∈ Finset.range q, if m = 0 then (-1 : ℤ) else 0 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact add_le_add (ih (by omega)) (ha q (Finset.mem_range.mpr hq))
  have hs := aux n le_rfl
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hn)] at hs
  omega

structure Rise (i : EvenIdx) : Prop where
  strong : D.Strong i
  up : D.a i = 1
  tests : ∀ b : Bool, D.kEdge i = D.changeI i b

theorem rise_tests (h : D.Rise i) (b : Bool) {p : ℝ}
    (hp : |p| ≤ Qval) (hl : |p-D.Bval i| ≤ 3*Dval/2) (hr : |p-D.Bval (i+1)| ≤ 3*Dval/2) :
    D.bTest i p b = 1 := by
  have h₁ := (D.local_identity i b hp hl hr).1
  rw [h.tests b, h.up] at h₁
  omega

theorem three_edges (h : D.Residual c) (hr : D.Run c i j) :
    D.Drop i ∧ D.Drop j ∧ j.val ≤ i.val+5 ∧
      ∃ m : EvenIdx, i.val < m.val ∧ m.val < j.val ∧ D.Rise m := by
  have dl := D.entering_drop h hr
  have dr := D.leaving_drop h hr
  have h₁ := h.close i j dl.strong dr.strong
  have h₂ := D.same_steps i j dl.strong dr.strong (dl.down.trans dr.down.symm) hr.ordered.le h₁
  obtain ⟨m,hm,hj,ha⟩ := D.intervening dl.down dr.down hr.ordered h₁ hr.stop
  have ht := D.run_change h hr m hm hj
  refine ⟨dl,dr,h₂,m,hm,hj,?_,ha,ht⟩
  by_contra hs
  have he := (D.local_rules m (by omega) false).2 hs
  rw [ht false,ha] at he
  omega


/-! ### One walk for the four endpoint tests -/

theorem shared_midpoint (hi : i.val < 25) (hj : j.val < 25)
    (hl : i.val ≤ j.val+2) (hr : j.val ≤ i.val+2) :
    ∃ p : ℝ, |p| ≤ Qval ∧ |p-D.Bval i| ≤ 3*Dval/2 ∧
      |p-D.Bval (i+1)| ≤ 3*Dval/2 ∧ |p-D.Bval j| ≤ 3*Dval/2 ∧
      |p-D.Bval (j+1)| ≤ 3*Dval/2 := by
  have el : D.Bval (i+1) = D.Bval i - Dval := by
    simpa only [ite_eq_right hi.ne,add_zero] using D.grid.next_B i
  have er : D.Bval (j+1) = D.Bval j - Dval := by
    simpa only [ite_eq_right hj.ne,add_zero] using D.grid.next_B j
  have h₁ : (i.val : ℝ) ≤ j.val + 2 := by exact_mod_cast hl
  have h₂ : (j.val : ℝ) ≤ i.val + 2 := by exact_mod_cast hr
  have h₃ := D.B_diff i j
  have h₄ := abs_le.mp (D.test i).bound
  have h₅ := abs_le.mp (D.test (j+1)).bound
  refine ⟨(D.Bval i + D.Bval (j+1))/2,?_⟩
  simp only [abs_le]
  unfold Dval at h₃ el er ⊢
  repeat' apply And.intro
  all_goals linarith

theorem shared_margin : 3*Dval/2 + ellVal = 7833/13 ∧ 7833/13 < (Tval : ℝ)/2 := by
  norm_num [Dval,ellVal,Tval]

theorem shared_gap (i : EvenIdx) (b : Bool) {p : ℝ}
    (hp : |p| ≤ Qval) (hl : |p-D.Bval i| ≤ 3*Dval/2) :
    hStar < |D.x i - B.runBlockBackward (yTest p b) 0| := by
  have hh := D.backward_gap i b (test_mem hp b) 0 (Nat.zero_le _)
  rw [D.start, test_shift] at hh
  linarith [(D.lam_bounds i b).2, shared_margin.1, shared_margin.2]

/-- Relative to any entrance height, the low and high ends of a strong
edge are within the full width excess plus w₁ of the respective extremes. -/
theorem strong_band (hi : D.Strong i) (k : EvenIdx) :
    let ε := B.entMark.width - Hval + w1Val
    D.x k - ε < D.x (D.endpoint i true) ∧
    D.x (D.endpoint i false) < D.x k + ε := by
  have h₁ : |D.x k - D.x (D.endpoint i false)| ≤ B.entMark.width :=
    B.entrance_distance (D.mesh _) (D.mesh _)
  have h₂ : |D.x (D.endpoint i true) - D.x k| ≤ B.entMark.width :=
    B.entrance_distance (D.mesh _) (D.mesh _)
  dsimp only
  constructor <;> linarith [D.high_low i hi, abs_le.mp h₁, abs_le.mp h₂]

private theorem straddle_gap {x y g : ℝ} (hl : hStar < |x-g|) (hr : hStar < |y-g|)
    (h : gtI y g - gtI x g = 1) : x+hStar < g ∧ g < y-hStar := by
  have hy : gtI y g = 1 := by have := gtI_range x g; have := gtI_range y g; omega
  have hx : gtI x g = 0 := by omega
  simp [gtI] at hy hx
  rw [abs_of_nonpos (by linarith)] at hl
  rw [abs_of_pos (by linarith)] at hr
  constructor <;> linarith

theorem shared_contradiction (hd : D.Drop i) (hu : D.Rise j)
    (hi : i.val < 25) (hj : j.val < 25)
    (hl : i.val ≤ j.val+2) (hr : j.val ≤ i.val+2) : False := by
  obtain ⟨p,hp,h₁,h₂,h₃,h₄⟩ := D.shared_midpoint hi hj hl hr
  obtain ⟨b,hb⟩ := D.drop_tests hd
  have hd₀ := (hb p hp h₁ h₂).1
  have hu₁ := D.rise_tests hu b hp h₃ h₄
  let g := B.runBlockBackward (yTest p b) 0
  change gtI (D.x (i+1)) g - gtI (D.x i) g = 0 at hd₀
  change gtI (D.x (j+1)) g - gtI (D.x j) g = 1 at hu₁
  have hg := straddle_gap (D.shared_gap j b hp h₃) (D.shared_gap (j+1) b hp h₄) hu₁
  change D.x j + hStar < g ∧ g < D.x (j+1) - hStar at hg
  have h₅ := (D.strong_band hd.strong j).2
  have h₆ := (D.strong_band hd.strong (j+1)).1
  norm_num [endpoint,hd.down] at h₅ h₆
  have hε : B.entMark.width-Hval+w1Val ≤ 1800 := by linarith [B.entrance_width]
  have ha : D.x (i+1) < g := by linarith
  have hb' : g < D.x i := by linarith
  norm_num [gtI,ha.not_gt,hb'] at hd₀

include D in
theorem contradiction : False := by
  obtain ⟨c,h⟩ := D.residual
  obtain ⟨i,j,hr⟩ := D.maximal_run h
  obtain ⟨hi,hj,hd,m,hl,hu,hm⟩ := D.three_edges h hr
  have he := hr.stop
  rcases show m.val ≤ i.val+2 ∨ j.val ≤ m.val+2 by omega with h₁ | h₂
  · exact D.shared_contradiction hi hm (by omega) (by omega) (by omega) h₁
  · exact D.shared_contradiction hj hm he (by omega) h₂ (by omega)

end ExitData
end TwoRefContext

/-- The positive-to-negative block forced by two references is impossible. -/
theorem no_two_ref_context (C : TwoRefContext) : False := by
  obtain ⟨B⟩ := C.exists_block
  obtain ⟨D⟩ := B.exit_data
  exact D.contradiction

end C95
