module

public import C95.Sec5_OddCycles

/-! §6. Inversion of a negative exit, the even grid, and fixed comparisons.
As in §§3–5, `Mesh` supplies the lattice condition and `InnerMesh` the two
inner margins. All heights and counts on the block use local vertex indices. -/
@[expose] public section
noncomputable section

namespace C95

def dir (s : Bool) : ℝ := if s then 1 else -1

theorem dir_cases (s : Bool) : dir s = 1 ∨ dir s = -1 := by cases s <;> simp [dir]

theorem sgn_pos {t : ℝ} (h : 0 < t) : sgn t = 1 := by simp [sgn, h]
theorem sgn_neg {t : ℝ} (h : t < 0) : sgn t = -1 := by simp [sgn, h, h.not_gt]

namespace TwoRefContext
variable {C : TwoRefContext} {i : ℕ} {t p : ℝ}

/-! ### Recovery on the side of the reference facing its final boundary -/

/-- Following the reference until control returns. While the gap exceeds
N - κ, even a step of size N cannot reverse the order and lose control. -/
theorem recover_control (hi : i ≤ C.n) (ht : Label t) (hp : C.Prefix i t p)
    (side : if 0 < t then p ≤ C.own t i else C.own t i ≤ p) :
    ∃ Y, C.Suffix i p Y ∧ C.Controlled C.U_main C.n t Y := by
  have hk : C.kappa C.U_main t ≤ Qval - 2 :=
    (min_le_right _ _).trans C.main_valid.2
  induction hi using Nat.decreasingInduction generalizing p with
  | self =>
    apply C.controlled_continuation le_rfl ht C.main_valid hp
    have ha : C.A t < 4 := by linarith [(C.A_bounds t).2, C.f_lt]
    rw [Controlled, gap, abs_le]
    unfold A at ha
    unfold own at side ⊢
    split at side <;> rename_i h <;> simp only [h, ↓reduceIte] at side ha ⊢ <;>
      constructor <;> linarith [hp.2.bounds]
  | of_succ i hi ih =>
    by_cases hc : C.Controlled C.U_main i t p
    · exact C.controlled_continuation hi.le ht C.main_valid hp hc
    have hg : Nval - C.kappa C.U_main t < |p - C.own t i| := lt_of_not_ge hc
    obtain ⟨b, hb, _, _⟩ := C.follow_step (t := t) (K := 0) hi hp.2
      (by change 0 < |p - _|; linarith)
      (by rw [sub_zero]; exact strip_distance hp.2 ((C.own t).mem _ hi.le))
    have hpre := C.prefix_step hi hp hb
    suffices ∃ Y, C.Suffix (i+1) (p + C.body[i].step b) Y ∧ C.Controlled C.U_main C.n t Y by
      obtain ⟨Y, hs, hY⟩ := this
      refine ⟨Y, ?_, hY⟩
      unfold Suffix
      rw [List.drop_eq_getElem_cons hi]
      exact .cons hp.2 b hs
    by_cases hn : C.Controlled C.U_main (i+1) t (p + C.body[i].step b)
    · exact C.controlled_continuation hi ht C.main_valid hpre hn
    apply ih hpre
    have hd := (C.size_bounds i hi).2
    have bounds (c : Bool) : -C.body[i].u ≤ C.body[i].step c ∧
        C.body[i].step c ≤ C.body[i].v := by
      cases c <;> simp only [Row.step_down, Row.step_up] <;>
        constructor <;> linarith [C.body[i].hu, C.body[i].hv]
    have h₁ := bounds b
    have h₂ := bounds (C.refBit t i hi)
    unfold Row.size at hd
    rw [Controlled, gap, C.ref_step t hi, abs_le] at hn
    rw [C.ref_step t hi]
    split at side <;> rename_i h <;> simp only [h, ↓reduceIte] <;>
      rcases lt_abs.mp hg with hg | hg <;> by_contra! hrev <;>
      apply hn <;> constructor <;> linarith

namespace RowMark
variable (R : C.RowMark)

/-- Safety concerns the actual projected bit only. -/
def Safe (b : Bool) : Prop :=
  ∀ ⦃t⦄, Mesh t → InnerMesh t → projBit R.row (R.input t) = b →
    C.Controlled C.U_main (R.idx+1) t (R.x t)

theorem safe_choice : R.Safe true ∨ R.Safe false := by
  by_cases h : R.Safe true
  · exact .inl h
  unfold Safe at h
  push Not at h
  obtain ⟨s, hs, _, es, hbad⟩ := h
  right
  intro t ht _ et
  have hle : R.input s ≤ R.input t := by
    by_contra! he
    exact Bool.noConfusion (et.symm.trans (projBit_mono R.row he.le es))
  rcases C.compatible R.hi C.main_valid (R.controlled hs) (R.controlled ht) hle with h | h
  · apply False.elim
    apply hbad
    rw [x, projVal, es]
    exact h.2
  · rw [x, projVal, et]
    exact h.2

/-- Loss 4 in (4), including the two units for the splice test. -/
theorem safe_suffix {b : Bool} (hb : R.Safe b) (ht : Mesh t) (it : InnerMesh t)
    (hsg : sgn t = dir b) :
    ∃ Y, C.Suffix (R.idx+1) (R.x t) Y ∧ Accurate t Y 2 := by
  have hp := R.prefix_x ht
  by_cases hc : C.Controlled C.U_main (R.idx+1) t (R.x t)
  · exact C.accurate_suffix R.hi ht.1 C.main_valid hp hc (C.inner_budget it.2)
  have hne : projBit R.row (R.input t) ≠ b := fun e => hc (hb ht it e)
  obtain ⟨he, ho, _⟩ := C.violation R.hi C.main_valid (R.controlled ht) (R.legal ht)
    (fun h => hc h.2)
  have side : if 0 < t then R.x t ≤ C.own t (R.idx+1) else C.own t (R.idx+1) ≤ R.x t := by
    rw [C.ref_step t R.hi, he, x, projVal]
    change (if 0 < t then _ ≤ C.own t R.idx + R.row.step _ else
      C.own t R.idx + R.row.step _ ≤ _)
    rcases ht.1.cases with h | h
    · have hpos : 0 < t := by linarith
      rw [sgn_pos hpos] at hsg
      have eb : b = true := by cases b <;> first | rfl | norm_num [dir] at hsg
      have e : projBit R.row (R.input t) = false := Bool.eq_false_iff.mpr (eb ▸ hne)
      rw [e] at ho
      change R.input t < C.own t R.idx at ho
      rw [ite_eq_left hpos, e, Bool.not_false, Row.step_up, Row.step_down]
      linarith [R.row.hu, R.row.hv]
    · have hneg : t < 0 := by linarith
      rw [sgn_neg hneg] at hsg
      have eb : b = false := by cases b <;> first | rfl | norm_num [dir] at hsg
      have e : projBit R.row (R.input t) = true := by
        cases e' : projBit R.row (R.input t)
        · exact (hne (e'.trans eb.symm)).elim
        · rfl
      rw [e] at ho
      change C.own t R.idx < R.input t at ho
      rw [ite_eq_right hneg.not_gt, e, Bool.not_true, Row.step_up, Row.step_down]
      linarith [R.row.hu, R.row.hv]
  obtain ⟨Y, hs, hY⟩ := recover_control R.hi ht.1 hp side
  exact ⟨Y, hs, C.accurate_end ht.1 (by simpa using hp.append hs) hY
    le_rfl (C.inner_budget it.2).2⟩

/-- The loss-4 form of (4) works even against an arbitrary bridge. -/
theorem safe_test {b : Bool} (hb : R.Safe b) (ht : Mesh t) (it : InnerMesh t)
    (hsg : sgn t = dir b) {s q : ℝ} (hp : C.Bridged (R.idx+1) s q)
    (hd : |t-s| ≤ Hval) (hdir : 0 ≤ t * (t-s)) :
    rho (t-s) - 4 < |q - R.x t| := by
  obtain ⟨Y, hs, hy⟩ := R.safe_suffix hb ht it hsg
  linarith [C.suffix_test ht.1 hd hdir hp hs hy]

theorem smaller_loss :
    ∃ γ : ℝ, (γ = 1 ∨ γ = -1) ∧ (γ = 1 → R.Safe true) ∧ (γ = -1 → R.Safe false) ∧
      ∀ ⦃t⦄, Mesh t → InnerMesh t → sgn t = γ →
        ∃ Y, C.Suffix (R.idx+1) (R.x t) Y ∧ Accurate t Y 2 := by
  rcases R.safe_choice with h | h
  · exact ⟨1, .inl rfl, fun _ => h, by norm_num, fun _ => R.safe_suffix h⟩
  · exact ⟨-1, .inr rfl, by norm_num, fun _ => h, fun _ => R.safe_suffix h⟩

/-! ### The real interval for both lifts, then scaling back to period H -/

theorem exit_slack (hk : k R.row ≤ 23) :
    1 ≤ W R.row - 2 * (Qval - 20) - 4 * liftErr R.row true := by
  change 1 ≤ Hval + k R.row - 2 * (Qval - 20) - 4 * (k R.row / 2 + 4)
  linarith

theorem exit_cross {s : ℝ} (hk : k R.row ≤ 23) (hs : Window true s) (ht : Window true t) :
    |R.F s - R.G t| ≤ |s - t| + liftErr R.row true := by
  have hd : |s - t| ≤ Qval - 20 := abs_le.mpr (by
    constructor <;> linarith [hs.2 rfl, ht.2 rfl])
  apply R.cross_unwrap hs ht
  linarith [R.exit_slack hk, R.FG_bound hs ht]

private theorem exit_lift {s : ℝ} (hk : k R.row ≤ 23) (a b : Bool)
    (hs : Window true s) (ht : Window true t) :
    |R.lift a s - R.lift b t| ≤ |s - t| + 2 * liftErr R.row true := by
  have hb := (abs_nonneg _).trans (R.paired hs)
  by_cases e : a = b
  · subst b; exact R.lift_bound a hs ht
  cases a <;> cases b <;> try contradiction
  · change |R.G s - R.F t| ≤ _
    rw [abs_sub_comm, abs_sub_comm s]
    linarith [R.exit_cross hk ht hs]
  · change |R.F s - R.G t| ≤ _
    linarith [R.exit_cross hk hs ht]

private theorem exit_interval (hk : k R.row ≤ 23) (hn : R.markSign = -1) :
    ∃ c : ℝ, ∀ (a : Bool) ⦃s⦄, Window true s →
      |R.lift a s + s - c| ≤ 2 * k R.row + 12 := by
  have l : Window true 10 := ⟨⟨by norm_num [Qval], by simpa using OnMesh.int 10⟩,
    by norm_num [Qval]⟩
  have r : Window true (Qval - 10) := ⟨⟨by norm_num [Qval], mesh_Q.sub l.1.2⟩,
    by norm_num [Qval]⟩
  obtain ⟨b, hb⟩ := R.inner_endpoints
  rw [hn, inc] at hb
  refine ⟨(R.lift b 10 + 10 + (R.lift b (Qval-10) + (Qval-10))) / 2, ?_⟩
  intro a s hs
  have hl := R.exit_lift hk b a l hs
  have hr := R.exit_lift hk a b hs r
  rw [abs_of_nonpos (by linarith [hs.2 rfl] : 10 - s ≤ 0), abs_le] at hl
  rw [abs_of_nonpos (by linarith [hs.2 rfl] : s - (Qval-10) ≤ 0), abs_le] at hr
  simp only [liftErr, loss, ite_true] at hl hr
  norm_num [Qval] at hb hl hr ⊢
  rw [abs_le]
  constructor <;> linarith

def scaleH := Hval / W R.row
def Ez := 9 * k R.row / 4 + 12

theorem scale_width : R.scaleH * W R.row = Hval := div_mul_cancel₀ _ R.width_pos.ne'

theorem scale_range : 0 ≤ R.scaleH ∧ R.scaleH ≤ 1 := by
  unfold scaleH
  exact ⟨div_nonneg (by norm_num [Hval]) R.width_pos.le,
    (div_le_one R.width_pos).mpr (le_add_of_nonneg_right R.k_nonneg)⟩

theorem scale_shrink {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ W R.row) :
    0 ≤ u - R.scaleH * u ∧ u - R.scaleH * u ≤ k R.row := by
  have h := R.scale_range.2
  have hh := mul_le_mul_of_nonneg_left hu' (sub_nonneg.mpr h)
  rw [sub_mul, sub_mul, R.scale_width, one_mul, one_mul] at hh
  exact ⟨sub_nonneg.mpr (mul_le_of_le_one_left hu h), by unfold W at hh; linarith⟩

theorem scaled_phase (hk : k R.row ≤ 23) (hn : R.markSign = -1) :
    ∃ c : ℝ, ∀ ⦃t⦄, Mesh t → InnerMesh t → |R.scaleH * R.V t + t - c| ≤ R.Ez := by
  obtain ⟨c, hc⟩ := R.exit_interval hk hn
  have aux (a : Bool) {s : ℝ} (hs : Window true s) :
      |R.scaleH * R.lift a s + s - (R.scaleH * c + k R.row / 4)| ≤ R.Ez := by
    have h := mul_le_mul_of_nonneg_left (hc a hs) R.scale_range.1
    rw [← abs_of_nonneg R.scale_range.1, ← abs_mul, abs_of_nonneg R.scale_range.1,
      mul_sub, mul_add] at h
    have h' := abs_le.mp (h.trans (mul_le_of_le_one_left
      (by linarith [R.k_nonneg]) R.scale_range.2))
    have hd := R.scale_shrink (u := 2*s) (by linarith [hs.1.pos])
      (by unfold W; linarith [hs.2 rfl, R.k_nonneg])
    rw [Ez, abs_le]
    constructor <;> linarith
  refine ⟨R.scaleH * c + k R.row / 4, ?_⟩
  intro t ht it
  rcases ht.1.cases with h | h
  · have hp : 0 < t := by linarith
    rw [R.V_pos (Half.of_pos ht hp)]
    exact aux true ⟨Half.of_pos ht hp, fun _ => by simpa only [InnerMesh, abs_of_pos hp] using it⟩
  · have hm : t < 0 := by linarith
    have hw : Window true (t + Qval) := by
      refine ⟨Half.of_neg ht hm, fun _ => ?_⟩
      rw [InnerMesh, abs_of_neg hm] at it
      constructor <;> linarith
    have e : R.scaleH * R.V t + t = R.scaleH * R.G (t + Qval) + (t + Qval) := by
      rw [V, ite_eq_right hm.not_gt, hn, mul_sub, neg_one_mul, mul_div_assoc',
        mul_neg, R.scale_width]
      linarith
    rw [e]
    exact aux false hw

/-- The two formulas for z₀ are the same rescaling of the left endpoint of (8). -/
def z0 (t : ℝ) := R.scaleH * (R.x t - projLo R.row)

theorem z0_bounds (ht : Mesh t) :
    0 ≤ R.z0 t ∧ R.z0 t ≤ Hval ∧
    0 ≤ R.x t - projLo R.row - R.z0 t ∧ R.x t - projLo R.row - R.z0 t ≤ k R.row := by
  have hx : projLo R.row ≤ R.x t ∧ R.x t ≤ projHi R.row := proj_contained (R.mem ht) _
  have hu := sub_nonneg.mpr hx.1
  have hw : R.x t - projLo R.row ≤ W R.row := by linarith [proj_width R.row]
  exact ⟨mul_nonneg R.scale_range.1 hu,
    (mul_le_mul_of_nonneg_left hw R.scale_range.1).trans_eq R.scale_width,
    R.scale_shrink hu hw⟩

theorem p0_Ez (hk : k R.row ≤ 23) : |p0 R.row| + R.Ez ≤ 347 / 4 := by
  have hp := (p0_abs R.row).trans (max_le (le_abs_self _) R.k_nonneg)
  change |p0 R.row| ≤ k R.row at hp
  unfold Ez
  linarith

end RowMark
end TwoRefContext

/-- The sign of the ideal height chooses which preimage to take. -/
def preimage (a : Row) (x y : ℝ) := if 0 < y then x + a.u else x - a.v
def raised (y : ℝ) := if 0 < y then y else y + Hval
def ExitMargin (y : ℝ) (margin : ℝ := 142) := margin ≤ |y| ∧ |y| ≤ Hval - margin

theorem raised_margin {y m : ℝ} (hy : ExitMargin y m) :
    m ≤ raised y ∧ raised y ≤ Hval - m := by
  unfold ExitMargin at hy
  unfold raised
  split
  · rw [abs_of_pos ‹_›] at hy; exact hy
  · rw [abs_of_nonpos (le_of_not_gt ‹_›)] at hy
    constructor <;> linarith

theorem ModW.representative {x y : ℝ} :
    ModW Hval y x ↔ ∃ j : ℤ, y = x + (j : ℝ) * Hval := by
  constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by linarith⟩

theorem ModW.raised {x y : ℝ} (h : ModW Hval y x) : ModW Hval (raised y) x := by
  unfold C95.raised
  split
  · exact h
  · exact ModW.trans ⟨1, by rw [Int.cast_one]; ring⟩ h

namespace TwoRefContext
variable {C : TwoRefContext} {t y : ℝ}

/-- The exact constants in (17) on the mesh. The proof has room for
a one-unit relaxation of the representative margins. -/
def TightInverts (C : TwoRefContext) (idx : ℕ) (γ t y : ℝ) : Prop :=
  ∃ p Y b, InStrip p ∧ C.Suffix idx p Y ∧ Accurate t Y b ∧
    |p - y| + b + 2 ≤ 563 / 4 ∧
    (sgn t = γ ∨ sgn y = γ → |p - y| + b + 2 ≤ 363 / 4)

/-- One actual suffix with endpoint error b. The same witnesses realize
both loss estimates, before choosing any prefix or comparison vertex. -/
def Inverts (C : TwoRefContext) (idx : ℕ) (γ t y : ℝ) : Prop :=
  ∃ p Y b, InStrip p ∧ C.Suffix idx p Y ∧ Accurate t Y b ∧
    |p - y| + b + 2 < ellVal ∧
    (sgn t = γ ∨ sgn y = γ → |p - y| + b + 2 < ellGVal)

namespace RowMark
variable (R : C.RowMark)

/-- The margin eliminates every translate except the one in [141,H-141]. -/
theorem preimage_phase (hk : k R.row ≤ 23) (hn : R.markSign = -1) :
    ∃ phase : ℝ, ∀ ⦃t y⦄, Mesh t → InnerMesh t → ModW Hval y (phase - t) →
      ExitMargin y 141 → |R.z0 t + p0 R.row - raised y| ≤ R.Ez := by
  obtain ⟨c, hc⟩ := R.scaled_phase hk hn
  refine ⟨c - R.scaleH * projLo R.row + p0 R.row, ?_⟩
  intro t y ht it hmod hy
  obtain ⟨j, hj⟩ := hmod.raised
  obtain ⟨m, hm⟩ := R.V_mod t
  have em : R.scaleH * R.V t - R.scaleH * R.x t = (m : ℝ) * Hval := by
    rw [← mul_sub, hm, mul_left_comm, R.scale_width]
  have h : ModW Hval (R.z0 t + p0 R.row - raised y) (R.scaleH * R.V t + t - c) := by
    refine ⟨-m - j, ?_⟩
    rw [z0, mul_sub, Int.cast_sub, Int.cast_neg, sub_mul, neg_mul]
    linarith
  apply h.unwrap (hc ht it)
  have hz := R.z0_bounds ht
  have hr := raised_margin hy
  have he := R.p0_Ez hk
  rw [← lt_sub_iff_add_lt, abs_lt]
  constructor <;> linarith [le_abs_self (p0 R.row), neg_le_abs (p0 R.row)]

/-- For nonnegative τ the two errors are δ and δ-k. For negative τ
they are δ-k and δ, where δ is the shrinkage in `z0_bounds`. -/
theorem preimage_error (ht : Mesh t) (y : ℝ) :
    |preimage R.row (R.x t) y - y - (R.z0 t + p0 R.row - raised y)| ≤ k R.row := by
  have hd := (R.z0_bounds ht).2.2
  unfold projLo at hd
  rw [abs_le]
  by_cases h : 0 ≤ tau R.row
  · rw [ite_eq_left h] at hd
    have he : k R.row = R.row.u + R.row.v - Hval := abs_of_nonneg h
    unfold preimage raised
    split <;> constructor <;> linarith
  · rw [ite_eq_right h] at hd
    have he : k R.row = -(R.row.u + R.row.v - Hval) := abs_of_neg (lt_of_not_ge h)
    rw [p0_zero (lt_of_not_ge h)]
    unfold preimage raised
    split <;> constructor <;> linarith

theorem preimage_mem (hk : k R.row ≤ 23) (hy : ExitMargin y 141)
    (he : |preimage R.row (R.x t) y - y| ≤ R.Ez + k R.row) :
    InStrip (preimage R.row (R.x t) y) := by
  have h := abs_sub_le (preimage R.row (R.x t) y) y 0
  rw [sub_zero, sub_zero] at h
  unfold InStrip
  unfold Ez at he
  linarith [hy.2]

private theorem enter {Y : ℝ} (hp : InStrip (preimage R.row (R.x t) y))
    (hs : C.Suffix (R.idx+1) (R.x t) Y) :
    C.Suffix R.idx (preimage R.row (R.x t) y) Y := by
  unfold Suffix
  rw [List.drop_eq_getElem_cons R.hi]
  apply Run.cons hp (decide (¬ 0 < y))
  change Strip _ (preimage R.row (R.x t) y + R.row.step _) _
  by_cases h : 0 < y
  · simpa [preimage, h] using hs
  · simpa [preimage, h] using hs

/-- If the projection has the opposite bit to the safe bit, the preimage
is the tracked input itself. In that case bypass the projected step. -/
theorem preimage_bypass {b : Bool} (hb : R.Safe b) (ht : Mesh t) (it : InnerMesh t)
    (hp : InStrip (preimage R.row (R.x t) y)) (hsg : sgn y = dir b) :
    ∃ Y, C.Suffix R.idx (preimage R.row (R.x t) y) Y ∧ Accurate t Y 2 := by
  by_cases e : projBit R.row (R.input t) = b
  · obtain ⟨Y, hs, hY⟩ := C.accurate_suffix R.hi ht.1 C.main_valid (R.prefix_x ht)
      (hb ht it e) (C.inner_budget it.2)
    exact ⟨Y, R.enter hp hs, hY⟩
  have eq : preimage R.row (R.x t) y = R.input t := by
    unfold preimage x projVal
    cases b <;> cases he : projBit R.row (R.input t) <;> try exact (e he).elim
    · have hn : ¬ 0 < y := by
        intro h; rw [sgn_pos h] at hsg; norm_num [dir] at hsg
      rw [ite_eq_right hn, Row.step_up, add_sub_cancel_right]
    · have h : 0 < y := by
        by_contra hn
        simp only [sgn, ite_eq_right hn, dir, ite_true] at hsg
        split at hsg <;> norm_num at hsg
      rw [ite_eq_left h, Row.step_down, neg_add_cancel_right]
  rw [eq]
  exact C.accurate_suffix R.hi.le ht.1 C.main_valid (R.controlled ht).path
    (R.controlled ht).control (C.inner_budget it.2)

theorem invert_row (hk : k R.row ≤ 23) (hn : R.markSign = -1) :
    ∃ phase γ : ℝ, (γ = 1 ∨ γ = -1) ∧
      ∀ ⦃t y⦄, Mesh t → InnerMesh t → ModW Hval y (phase - t) →
        ExitMargin y 141 → C.TightInverts R.idx γ t y := by
  obtain ⟨phase, hphase⟩ := R.preimage_phase hk hn
  obtain ⟨b, hb⟩ : ∃ b, R.Safe b := by
    rcases R.safe_choice with h | h <;> exact ⟨_, h⟩
  refine ⟨phase, dir b, dir_cases b, ?_⟩
  intro t y ht it hmod hy
  let p := preimage R.row (R.x t) y
  have he : |p - y| ≤ R.Ez + k R.row := by
    have e := abs_le.mp (R.preimage_error ht y)
    have h := abs_le.mp (hphase ht it hmod hy)
    unfold p
    rw [abs_le]; constructor <;> linarith
  have hp := R.preimage_mem hk hy he
  unfold Ez at he
  by_cases good : sgn t = dir b ∨ sgn y = dir b
  · have hsmall : ∃ Y, C.Suffix R.idx p Y ∧ Accurate t Y 2 := by
      rcases good with h | h
      · obtain ⟨Y, hs, hY⟩ := R.safe_suffix hb ht it h
        exact ⟨Y, R.enter hp hs, hY⟩
      · exact R.preimage_bypass hb ht it hp h
    obtain ⟨Y, hs, hY⟩ := hsmall
    have hbound : |p - y| + 2 + 2 ≤ 363 / 4 := by linarith
    exact ⟨p, Y, 2, hp, hs, hY, by linarith, fun _ => hbound⟩
  · obtain ⟨Y, hs, hY⟩ := C.inner_step_suffix R.hi (R.controlled ht) it (R.legal ht)
    have hbound : |p - y| + (2 * k R.row + 6) + 2 ≤ 563 / 4 := by linarith
    exact ⟨p, Y, 2 * k R.row + 6, hp, R.enter hp hs, hY, hbound, fun h => (good h).elim⟩

end RowMark

private theorem final_ideal (ht : Label t) (hm : ModW Hval y (0 - t))
    (hy : ExitMargin y 141) : Accurate t y 0 := by
  have h := abs_le.mp hy.2
  rw [zero_sub] at hm
  rw [accurate_iff ht]
  rcases ht.cases with ht | ht
  · rw [sgn_pos (by linarith : 0 < t), one_mul]
    rcases le_total (y + t) Qval with e | e
    · left
      rw [hm.eq_of_lt (abs_lt.mpr (by constructor <;> linarith)), sub_self, abs_zero]
    · right
      have hh : ModW Hval y (Hval - t) := hm.trans ⟨-1, by push_cast; ring⟩
      rw [hh.eq_of_lt (abs_lt.mpr (by constructor <;> linarith)), sub_self, abs_zero]
  · rw [sgn_neg (by linarith : t < 0), neg_one_mul]
    rcases le_total (-Qval) (y + t) with e | e
    · left
      rw [hm.eq_of_lt (abs_lt.mpr (by constructor <;> linarith)), sub_self, abs_zero]
    · right
      have hh : ModW Hval y (-Hval - t) := hm.trans ⟨1, by push_cast; ring⟩
      rw [hh.eq_of_lt (abs_lt.mpr (by constructor <;> linarith)), sub_self, abs_zero]

/-- Equation (17) for all inner mesh labels and all eligible representatives. -/
structure ExitInversion (B : C.BlockContext) where
  Cphase : ℝ
  gamma : ℝ
  gamma_cases : gamma = 1 ∨ gamma = -1
  mesh_invert : ∀ ⦃t y⦄, Mesh t → InnerMesh t → ModW Hval y (Cphase - t) →
    ExitMargin y 141 → C.TightInverts B.exitVertex gamma t y

theorem BlockContext.exit_inversion (B : C.BlockContext) : Nonempty (ExitInversion B) := by
  rcases exit_is_final_or_close B with he | ⟨i, hi, hm, he, hl, hu⟩
  · refine ⟨⟨0, 1, .inl rfl, ?_⟩⟩
    intro t y ht _ hmod hy
    have hy' : InStrip y := by unfold InStrip; linarith [hy.2]
    have hv : B.exitVertex = C.n := by rw [BlockContext.exitVertex, he]; rfl
    rw [hv]
    refine ⟨y, y, 0, hy', ?_, final_ideal ht.1 hmod hy, ?_, fun _ => ?_⟩
    · unfold Suffix n
      rw [List.drop_length]
      exact .nil hy'
    · norm_num
    · norm_num
  · let R : C.RowMark := ⟨i, hi, hm⟩
    have hk : k R.row ≤ 23 := abs_le.mpr ⟨by change _ ≤ C.body[i].size - Hval; linarith, hu⟩
    have hn := B.exit_neg
    rw [he] at hn
    obtain ⟨c, γ, hγ, inv⟩ := R.invert_row hk hn
    refine ⟨⟨c, γ, hγ, ?_⟩⟩
    rw [BlockContext.exitVertex, he]
    exact inv

end TwoRefContext

/-! ### Extension to the entire inner interval

`InnerMesh` in §3 is the margin predicate alone. For labels off the
lattice, use a nearby inner mesh point. Only the suffix is transferred,
never a tracked height. Each of the two costs increases by at most 1/13. -/

theorem InnerMesh.label {t : ℝ} (it : InnerMesh t) : Label t :=
  ⟨by linarith [it.1], by linarith [it.2]⟩

private theorem nearby_inner {t : ℝ} (it : InnerMesh t) :
    ∃ u, Mesh u ∧ InnerMesh u ∧ |t-u| < 1/13 := by
  let m := ⌊t*13⌋
  let u := (m : ℝ) / 13
  have h : u ≤ t := by unfold u m; linarith [Int.floor_le (t*13)]
  have h' : t < u + 1/13 := by unfold u m; linarith [Int.lt_floor_add_one (t*13)]
  have iu : InnerMesh u := by
    rcases it.label.cases with ht | ht
    · rw [InnerMesh, abs_of_pos (by linarith : 0 < t)] at it
      have hl : (130 : ℤ) ≤ m := Int.le_floor.mpr (by push_cast; linarith)
      have hl' : (130 : ℝ) ≤ m := by exact_mod_cast hl
      rw [InnerMesh, abs_of_pos (by linarith : 0 < u)]
      exact ⟨by unfold u; linarith, by linarith⟩
    · rw [InnerMesh, abs_of_neg (by linarith : t < 0)] at it
      have hl : (-51870 : ℤ) ≤ m := Int.le_floor.mpr (by push_cast; linarith)
      have hl' : (-51870 : ℝ) ≤ m := by exact_mod_cast hl
      rw [InnerMesh, abs_of_neg (by linarith : u < 0)]
      exact ⟨by linarith, by unfold u; linarith⟩
  exact ⟨u, ⟨iu.label, m, rfl⟩, iu, by rw [abs_lt]; constructor <;> linarith⟩

private theorem nearby_sign {x y : ℝ} (h : 2 ≤ |x|) (hd : |x-y| < 1/13) : sgn x = sgn y := by
  rw [abs_lt] at hd
  rcases le_abs.mp h with h | h
  · rw [sgn_pos (by linarith : 0 < x), sgn_pos (by linarith : 0 < y)]
  · rw [sgn_neg (by linarith : x < 0), sgn_neg (by linarith : y < 0)]

namespace TwoRefContext
variable {C : TwoRefContext} {B : C.BlockContext} {t y : ℝ}

/-- Equation (17) even with just the two inner margins as a hypothesis.
On the original lattice `mesh_invert` gives the unrounded bounds. -/
theorem ExitInversion.invert (E : ExitInversion B) (it : InnerMesh t)
    (hm : ModW Hval y (E.Cphase - t)) (hy : ExitMargin y) :
    C.Inverts B.exitVertex E.gamma t y := by
  by_cases hl : Mesh t
  · have hm' : ExitMargin y 141 := by constructor <;> linarith [hy.1, hy.2]
    obtain ⟨p, Y, b, hp, hY, hb, h₁, h₂⟩ := E.mesh_invert hl it hm hm'
    exact ⟨p, Y, b, hp, hY, hb, by linarith, fun h => by linarith [h₂ h]⟩
  obtain ⟨u, hu, iu, hd⟩ := nearby_inner it
  let v := y + (t-u)
  have hmod : ModW Hval v (E.Cphase-u) := by
    obtain ⟨j, hj⟩ := hm
    exact ⟨j, by unfold v; linarith⟩
  have hv : |y-v| < 1/13 := by
    rw [abs_sub_comm, show v - y = t-u by unfold v; ring]; exact hd
  have hm' : ExitMargin v 141 := by
    have e := abs_le.mp (abs_abs_sub_abs_le y v)
    constructor <;> linarith [hy.1, hy.2]
  have ht := nearby_sign it.label.1 hd
  have hs := nearby_sign (by linarith [hy.1] : 2 ≤ |y|) hv
  obtain ⟨p, Y, b, hp, hY, hb, h₁, h₂⟩ := E.mesh_invert hu iu hmod hm'
  have hp' := abs_sub_le p v y
  rw [abs_sub_comm v y] at hp'
  refine ⟨p, Y, b+1/13, hp, hY, ?_, by linarith, ?_⟩
  · rw [accurate_iff hu.1] at hb
    rw [accurate_iff it.label, ht]
    have e := abs_lt.mp hd
    rcases hb with hb | hb
    · left; rw [abs_le] at hb ⊢; constructor <;> linarith
    · right; rw [abs_le] at hb ⊢; constructor <;> linarith
  · rw [ht, hs]
    intro h
    linarith [h₂ h]

end TwoRefContext

/-! ### Exact antipodes and test heights -/

def antiLabel (t : ℝ) := if 0 < t then t - Qval else t + Qval

theorem antiLabel_spec {t : ℝ} (ht : Mesh t) (it : InnerMesh t) :
    Mesh (antiLabel t) ∧ InnerMesh (antiLabel t) ∧ |t - antiLabel t| = Qval := by
  refine ⟨ht.antipode, ?_⟩
  unfold InnerMesh at it ⊢
  rcases ht.1.cases with h | h
  · have e : 0 < t := by linarith
    rw [abs_of_pos e] at it
    rw [antiLabel, ite_eq_left e, abs_of_neg (by linarith : t - Qval < 0),
      abs_of_pos (by linarith)]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · have e : t < 0 := by linarith
    rw [abs_of_neg e] at it
    rw [antiLabel, ite_eq_right e.not_gt, abs_of_pos (by linarith : 0 < t + Qval),
      abs_of_neg (by linarith)]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem antipode_signs {t u : ℝ} (ht : Label t) (hu : Label u) (hd : |t - u| = Qval) :
    (0 < t ∧ u < 0) ∨ (t < 0 ∧ 0 < u) := by
  have h := le_abs.mp hd.ge
  rcases ht.cases with ht | ht <;> rcases hu.cases with hu | hu <;>
    rcases h with h | h <;> first | linarith | left; constructor <;> linarith |
      right; constructor <;> linarith

def yTest (r : ℝ) (s : Bool) := if s then r + Qval else r - Qval

theorem test_margin {r : ℝ} (hr : |r| ≤ Qval - 142) (s : Bool) :
    ExitMargin (yTest r s) ∧ sgn (yTest r s) = dir s := by
  rw [abs_le] at hr
  cases s
  · have h : yTest r false < 0 := by change r - Qval < 0; linarith
    rw [ExitMargin, abs_of_neg h, sgn_neg h]
    exact ⟨by change _ ≤ -(r-Qval) ∧ -(r-Qval) ≤ _; constructor <;> linarith, rfl⟩
  · have h : 0 < yTest r true := by change 0 < r + Qval; linarith
    rw [ExitMargin, abs_of_pos h, sgn_pos h]
    exact ⟨by change _ ≤ r+Qval ∧ r+Qval ≤ _; constructor <;> linarith, rfl⟩

/-- A prefix label t, its suffix label u, and the residue r for t.
No lower bound on |r| is needed, in particular for the extra point of §8. -/
structure TestAt (phase t u r : ℝ) : Prop where
  mesh : Mesh t
  inner : InnerMesh t
  other : Mesh u
  other_inner : InnerMesh u
  dist : |t - u| = Qval
  residue : ModW Hval r (phase - t)
  bound : |r| ≤ Qval - 142

namespace TestAt
variable {c t u r : ℝ}

theorem of_label (ht : Mesh t) (it : InnerMesh t) (hm : ModW Hval r (c - t))
    (hr : |r| ≤ Qval - 142) : TestAt c t (antiLabel t) r :=
  let h := antiLabel_spec ht it
  ⟨ht, it, h.1, h.2.1, h.2.2, hm, hr⟩

/-- On the chosen B branch, it suffices to check the one ideal test used. -/
theorem of_margin (ht : Mesh t) (it : InnerMesh t) (hm : ModW Hval r (c - t))
    (hr : |r| ≤ Qval) (s : Bool) (hy : ExitMargin (yTest r s)) :
    TestAt c t (antiLabel t) r := by
  apply of_label ht it hm
  rw [abs_le] at hr ⊢
  cases s
  · change ExitMargin (r-Qval) at hy
    rw [ExitMargin, abs_of_nonpos (by linarith : r-Qval ≤ 0)] at hy
    constructor <;> linarith
  · change ExitMargin (r+Qval) at hy
    rw [ExitMargin, abs_of_nonneg (by linarith : 0 ≤ r+Qval)] at hy
    constructor <;> linarith

theorem test_mod (h : TestAt c t u r) (s : Bool) :
    ModW Hval (yTest r s) (c - u) := by
  obtain ⟨j, hj⟩ := h.residue
  rcases abs_choice (t-u) with e | e <;> rw [h.dist] at e <;> cases s <;>
    simp only [yTest, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨j-1, by rw [Int.cast_sub, sub_mul, Int.cast_one]; linarith⟩
  · exact ⟨j, by linarith⟩
  · exact ⟨j, by linarith⟩
  · exact ⟨j+1, by rw [Int.cast_add, add_mul, Int.cast_one]; linarith⟩

end TestAt

namespace TwoRefContext
variable {C : TwoRefContext} {B : C.BlockContext} {t u r y : ℝ}

namespace ExitInversion
variable (E : ExitInversion B)

def lam (u : ℝ) (s : Bool) : ℝ :=
  if dir s = E.gamma ∨ sgn u = E.gamma then ellGVal else ellVal

theorem lam_bounds (u : ℝ) (s : Bool) : ellGVal ≤ E.lam u s ∧ E.lam u s ≤ ellVal := by
  unfold lam; split <;> norm_num [ellVal, ellGVal]

/-- The witnesses work simultaneously against every exact antipodal
label. This is the bound on Φ before either join, including the mismatch. -/
theorem against_all (iu : InnerMesh u) (hm : ModW Hval y (E.Cphase - u))
    (hy : ExitMargin y) :
    ∃ p Y, InStrip p ∧ C.Suffix B.exitVertex p Y ∧ ∀ ⦃t⦄, Label t → |t-u| = Qval →
      Qval - ellVal + |p-y| < C.Phi (t+Y) ∧
      (sgn u = E.gamma ∨ sgn y = E.gamma → Qval - ellGVal + |p-y| < C.Phi (t+Y)) := by
  obtain ⟨p, Y, b, hp, hsuf, ha, h₁, h₂⟩ := E.invert iu hm hy
  refine ⟨p, Y, hp, hsuf, ?_⟩
  intro t ht htu
  have hd : |u - t| = Qval := (abs_sub_comm ..).trans htu
  have hr : rho (u - t) = Qval := (rho_eq_abs hd.le).trans hd
  have ho : u * t ≤ 0 := by
    rcases antipode_signs ht iu.label htu with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg h.2.le h.1.le
    · exact mul_nonpos_of_nonneg_of_nonpos h.2.le h.1.le
  have hdist : |u - t| ≤ Hval := by linarith
  have hl : Qval - b - 2 ≤ C.Phi (t+Y) := by
    rw [← hr]
    rcases ha with ha | ha
    · exact C.central_test hdist ha
    · exact C.outer_test iu.label hdist (opposite_direction ho) ha
  exact ⟨by linarith, fun h => by linarith [h₂ h]⟩

theorem usable (h : TestAt E.Cphase t u r) (s : Bool) :
    ∃ p Y, InStrip p ∧ C.Suffix B.exitVertex p Y ∧
      Qval - E.lam u s + |p - yTest r s| < C.Phi (t + Y) := by
  obtain ⟨hy, hs⟩ := test_margin h.bound s
  obtain ⟨p, Y, hp, hsuf, hY⟩ := E.against_all h.other_inner (h.test_mod s) hy
  obtain ⟨h₁, h₂⟩ := hY h.mesh.1 h.dist
  refine ⟨p, Y, hp, hsuf, ?_⟩
  unfold lam
  split
  next hgood => exact h₂ (by rw [hs]; exact hgood.symm)
  next => exact h₁

end ExitInversion
end TwoRefContext

/-! ### A simultaneous 26-point grid -/

abbrev EvenIdx := Fin 26

theorem even_antipode_twice (i : EvenIdx) : i + 13 + 13 = i := by
  apply Fin.ext
  simp only [Fin.val_add, show (13 : EvenIdx).val = 13 from rfl]
  omega

/-- Distance from every multiple of D. A translate by 21 avoids any
excluded interval containing the original point. -/
def AvoidsD (x : ℝ) := ∀ j : ℤ, 10 ≤ |x - (j : ℝ) * Dval|

theorem avoidsD_choice (x : ℝ) : AvoidsD x ∨ AvoidsD (x - 21) := by
  by_contra! h
  unfold AvoidsD at h
  push Not at h
  obtain ⟨⟨m, hm⟩, n, hn⟩ := h
  have hd : ModW Dval ((m : ℝ) * Dval) ((n : ℝ) * Dval) :=
    ⟨m-n, by rw [Int.cast_sub, sub_mul]⟩
  rw [abs_lt] at hm hn
  have hD : 41 < Dval := by norm_num [Dval]
  have he := hd.eq_of_lt (abs_lt.mpr (by constructor <;> linarith))
  linarith

/-- The starting point is free, so the same construction also works in §8. -/
theorem mesh_shift (phase start : ℝ) :
    ∃ θ, start ≤ θ ∧ θ < start + 22 ∧ OnMesh (phase - θ) ∧ AvoidsD (phase - θ) := by
  let m := ⌊(phase - start) * 13⌋
  let θ := phase - (m : ℝ) / 13
  have h₀ : start ≤ θ := by
    unfold θ m; linarith [Int.floor_le ((phase-start)*13)]
  have h₁ : θ < start + 1/13 := by
    unfold θ m; linarith [Int.lt_floor_add_one ((phase-start)*13)]
  have hm : OnMesh (phase - θ) := ⟨m, by unfold θ; ring⟩
  rcases avoidsD_choice (phase - θ) with h | h
  · exact ⟨θ, h₀, by linarith, hm, h⟩
  · refine ⟨θ+21, by linarith, by linarith, ?_⟩
    rw [← sub_sub]
    exact ⟨hm.sub (by simpa using OnMesh.int 21), h⟩

theorem AvoidsD.translate {x : ℝ} (h : AvoidsD x) (m : ℤ) :
    AvoidsD (x - (m : ℝ) * Dval) := by
  intro j
  rw [sub_sub, ← add_mul, ← Int.cast_add]
  exact h _

theorem mesh_D_mul (m : ℤ) : OnMesh ((m : ℝ) * Dval) :=
  ⟨m * 4000, by push_cast; unfold Dval; ring⟩

def gridLabel (x : ℝ) := nearest Hval 0 x

theorem gridLabel_spec {c r : ℝ} (hm : OnMesh (c - r)) (ha : AvoidsD (c - r)) :
    Mesh (gridLabel (c - r)) ∧ InnerMesh (gridLabel (c - r)) ∧
    ModW Hval r (c - gridLabel (c - r)) := by
  obtain ⟨j, hj⟩ := nearest_mod Hval 0 (c - r)
  change gridLabel (c-r) - (c-r) = (j : ℝ) * Hval at hj
  have he : gridLabel (c-r) = c-r - ((↑(-26*j : ℤ) : ℝ) * Dval) := by
    push_cast
    unfold Hval at hj
    unfold Dval
    linarith
  have hm' : OnMesh (gridLabel (c-r)) := he.symm ▸ hm.sub (mesh_D_mul (-26*j))
  have ha' : AvoidsD (gridLabel (c-r)) := he.symm ▸ ha.translate (-26*j)
  have h₀ : 10 ≤ |gridLabel (c-r)| := by simpa using ha' 0
  have hq : |gridLabel (c-r)| ≤ Qval := by
    simpa only [gridLabel, nearest, sub_zero, rho] using rho_le_Q (c-r)
  have h₁ : |gridLabel (c-r)| ≤ Qval - 10 := by
    have hp := ha' 13
    have hn := ha' (-13)
    norm_num [Dval, le_abs] at hp hn
    rw [abs_le] at hq ⊢
    rcases hp with hp | hp <;> rcases hn with hn | hn <;> constructor <;> linarith
  exact ⟨⟨⟨by linarith, by linarith⟩, hm'⟩, ⟨h₀, h₁⟩, j, by linarith⟩

/-- The construction of an extra test label near any prescribed inner
residue, including the target shifted by 25γ in §8. -/
theorem test_near (phase target : ℝ) (ht : |target| ≤ Qval - 142 - 11) :
    ∃ r t, |r-target| ≤ 11 ∧ TestAt phase t (antiLabel t) r := by
  obtain ⟨r, hl, hr, hm, ha⟩ := mesh_shift phase (target - 11)
  obtain ⟨h, it, he⟩ := gridLabel_spec hm ha
  have hd : |r-target| ≤ 11 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨r, _, hd, TestAt.of_label h it he ?_⟩
  rw [abs_le] at hd ht ⊢
  constructor <;> linarith

structure EvenGrid (phase : ℝ) where
  theta : ℝ
  lo : 142 ≤ theta
  hi : theta ≤ 164
  mesh : OnMesh (phase - theta)
  avoid : AvoidsD (phase - theta)

theorem even_grid (phase : ℝ) : Nonempty (EvenGrid phase) := by
  obtain ⟨θ, hl, hr, hm, ha⟩ := mesh_shift phase 142
  exact ⟨θ, hl, by linarith, hm, ha⟩

namespace EvenGrid
variable {phase : ℝ} (G : EvenGrid phase)

/-- Decreasing in B, hence increasing in circular label order. -/
def Bval (i : EvenIdx) := G.theta + (12 - (i.val : ℝ)) * Dval
def t (i : EvenIdx) := gridLabel (phase - G.Bval i)
def A (i : EvenIdx) := |G.Bval i|

theorem halves (i : EvenIdx) :
    (i.val < 13 ∧ 142 ≤ G.Bval i ∧ G.Bval i ≤ Qval - 142) ∨
    (13 ≤ i.val ∧ -Qval + 142 ≤ G.Bval i ∧ G.Bval i ≤ -142) := by
  have hn : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  have hu : (i.val : ℝ) ≤ 25 := by exact_mod_cast (show i.val ≤ 25 by omega)
  unfold Bval Dval
  by_cases h : i.val < 13
  · have hl : (i.val : ℝ) ≤ 12 := by exact_mod_cast (show i.val ≤ 12 by omega)
    exact .inl ⟨h, by linarith [G.lo], by linarith [G.hi]⟩
  · have hl : (13 : ℝ) ≤ i.val := by exact_mod_cast le_of_not_gt h
    exact .inr ⟨le_of_not_gt h, by linarith [G.lo], by linarith [G.hi]⟩

theorem bounds (i : EvenIdx) : 142 ≤ |G.Bval i| ∧ |G.Bval i| ≤ Qval - 142 := by
  rcases G.halves i with ⟨_, h, h'⟩ | ⟨_, h, h'⟩
  · rw [abs_of_pos (by linarith)]; exact ⟨h, h'⟩
  · rw [abs_of_neg (by linarith)]; constructor <;> linarith

theorem label (i : EvenIdx) :
    Mesh (G.t i) ∧ InnerMesh (G.t i) ∧ ModW Hval (G.Bval i) (phase - G.t i) := by
  have he : phase - G.Bval i = phase - G.theta - ((↑(12 - (i.val : ℤ) : ℤ) : ℝ) * Dval) := by
    unfold Bval; push_cast; ring
  apply gridLabel_spec
  · rw [he]; exact G.mesh.sub (mesh_D_mul _)
  · rw [he]; exact G.avoid.translate _

theorem residues (r : ℝ) : (∃ i, G.Bval i = r) ↔
    ∃ j : Fin 13, r = G.theta + (j.val : ℝ) * Dval ∨
      r = -Qval + G.theta + (j.val : ℝ) * Dval := by
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : i.val < 13
    · refine ⟨⟨12 - i.val, by omega⟩, .inl ?_⟩
      simp only [Bval, Nat.cast_sub (by omega : i.val ≤ 12), Nat.cast_ofNat]
    · refine ⟨⟨25 - i.val, by omega⟩, .inr ?_⟩
      simp only [Bval, Nat.cast_sub (by omega : i.val ≤ 25)]
      push_cast; unfold Dval Qval; ring
  · rintro ⟨j, rfl | rfl⟩
    · refine ⟨⟨12 - j.val, by omega⟩, ?_⟩
      rw [Bval, Fin.val_mk, Nat.cast_sub (by omega : j.val ≤ 12)]
      push_cast; ring
    · refine ⟨⟨25 - j.val, by omega⟩, ?_⟩
      rw [Bval, Fin.val_mk, Nat.cast_sub (by omega : j.val ≤ 25)]
      push_cast; unfold Dval Qval; ring

theorem cuts :
    G.Bval 0 = Qval + G.theta - Dval ∧ G.Bval 12 = G.theta ∧
    G.Bval 13 = G.theta - Dval ∧ G.Bval 25 = -Qval + G.theta := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [Bval, Dval, Qval, EvenIdx, Fin.val_ofNat] <;> ring

theorem next_B (i : EvenIdx) :
    G.Bval (i+1) = G.Bval i - Dval + (if i.val = 25 then Hval else 0) := by
  have h : (i+1).val = (i.val+1) % 26 := Fin.val_add _ _
  unfold Bval Dval Hval
  split
  · rw [show (i+1).val = 0 by omega, ‹i.val = 25›]
    push_cast; ring
  · rw [show (i+1).val = i.val+1 by omega]
    push_cast; ring

theorem anti_B (i : EvenIdx) :
    (0 < G.Bval i ∧ G.Bval (i+13) = G.Bval i - Qval) ∨
    (G.Bval i < 0 ∧ G.Bval (i+13) = G.Bval i + Qval) := by
  have h : (i+13).val = (i.val+13) % 26 := Fin.val_add _ _
  rcases G.halves i with ⟨hi, hl, _⟩ | ⟨hi, _, hr⟩
  · left; refine ⟨by linarith, ?_⟩
    unfold Bval Dval Qval
    rw [show (i+13).val = i.val+13 by omega]
    push_cast; ring
  · right; refine ⟨by linarith, ?_⟩
    have e : ((i+13).val : ℝ) + 13 = i.val := by
      exact_mod_cast (show (i+13).val + 13 = i.val by omega)
    unfold Bval Dval Qval
    linarith

theorem anti_A (i : EvenIdx) : G.A i + G.A (i+13) = Qval := by
  have h := abs_le.mp (G.bounds i).2
  unfold A
  rcases G.anti_B i with ⟨hp, he⟩ | ⟨hn, he⟩
  · rw [he, abs_of_pos hp, abs_of_neg (by linarith)]; ring
  · rw [he, abs_of_neg hn, abs_of_pos (by linarith)]; ring

theorem anti_t (i : EvenIdx) : G.t (i+13) = antiLabel (G.t i) := by
  obtain ⟨ht, it, hm⟩ := G.label i
  obtain ⟨hu, _, hn⟩ := G.label (i+13)
  have h := TestAt.of_label ht it hm (G.bounds i).2
  have he : ModW Hval (G.Bval (i+13)) (phase - antiLabel (G.t i)) := by
    rcases G.anti_B i with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact h.test_mod false
    · exact h.test_mod true
  have hd := hn.symm.trans he
  have heq := hd.eq_of_lt (by
    rw [sub_sub_sub_cancel_left, abs_lt]
    constructor <;> linarith [abs_le.mp hu.1.2, abs_le.mp h.other.1.2])
  exact sub_right_inj.mp heq

theorem test (i : EvenIdx) : TestAt phase (G.t i) (G.t (i+13)) (G.Bval i) := by
  obtain ⟨ht, it, hm⟩ := G.label i
  rw [G.anti_t]
  exact TestAt.of_label ht it hm (G.bounds i).2

theorem t_injective : Function.Injective G.t := by
  intro i j he
  have hi := (G.label i).2.2
  rw [he] at hi
  have hj := (G.label j).2.2
  have e := (hi.trans hj.symm).eq_of_lt (by
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp (G.bounds i).2, abs_le.mp (G.bounds j).2])
  unfold Bval Dval at e
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = j.val by linarith)

/-- The positive label step includes one full period exactly at the label wrap. -/
theorem next_t (i : EvenIdx) :
    G.t (i+1) + (wrapBit (G.t i) (G.t (i+1)) : ℝ) * Hval = G.t i + Dval := by
  obtain ⟨m, hm⟩ := (G.label i).2.2
  obtain ⟨n, hn⟩ := (G.label (i+1)).2.2
  have hd : ModW Hval (G.t (i+1)) (G.t i + Dval) := by
    rw [G.next_B] at hn
    split at hn
    · exact ⟨n-m-1, by rw [Int.cast_sub, Int.cast_sub, Int.cast_one, sub_mul, sub_mul]; linarith⟩
    · exact ⟨n-m, by rw [Int.cast_sub, sub_mul]; linarith⟩
  have h₁ := abs_le.mp (G.label i).2.1.2
  have h₂ := abs_le.mp (G.label (i+1)).2.1.2
  have hD : 0 < Dval ∧ Dval < 310 := by norm_num [Dval]
  unfold wrapBit
  split
  next h =>
    rw [Int.cast_one, one_mul]
    have he : ModW Hval (G.t (i+1) + Hval) (G.t (i+1)) := ⟨1, by push_cast; ring⟩
    exact (he.trans hd).eq_of_lt (abs_lt.mpr (by constructor <;> linarith))
  next h =>
    rw [Int.cast_zero, zero_mul, add_zero]
    apply hd.eq_of_lt
    rw [abs_lt]
    by_cases hp : 0 < G.t i
    · have hn' : 0 ≤ G.t (i+1) := le_of_not_gt (fun hh => h ⟨hp, hh⟩)
      constructor <;> linarith
    · constructor <;> linarith

end EvenGrid


/-! ### Paths on a block

The count is integral. Its cast agrees row by row with §4's `countBit`.
Legality is a separate predicate so the greedy functions take a bare real. -/

structure Walk (rs : List Row) where
  height : ℕ → ℝ
  bit : ℕ → Bool
  step : ∀ j (hj : j < rs.length), height (j+1) = height j + rs[j].step (bit j)

namespace Walk
variable {rs : List Row} {a : Row} {x y : ℝ}

instance : CoeFun (Walk rs) (fun _ => ℕ → ℝ) := ⟨height⟩

def z (F : Walk rs) := F rs.length
def Legal (F : Walk rs) := ∀ j ≤ rs.length, InStrip (F j)

def path (F : Walk rs) (hf : F.Legal) : StripPath rs :=
  ⟨F.height, hf, fun j hj => ⟨F.bit j, F.step j hj⟩⟩

def Forward (F : Walk rs) := F.Legal ∧
  ∀ j (hj : j < rs.length), Cuts.Allows rs[j].mid (F j) (F.bit j)
def Backward (G : Walk rs) := G.Legal ∧
  ∀ j (hj : j < rs.length), Cuts.Allows (-rs[j].mid) (G (j+1)) (!(G.bit j))

def countTo (F : Walk rs) : ℕ → ℤ
  | 0 => 0
  | j+1 => F.countTo j + if hj : j < rs.length then
      (if Hval < rs[j].size ∧ F.bit j then 1 else 0) else 0

def K (F : Walk rs) : ℤ := F.countTo rs.length

theorem count_succ (F : Walk rs) (j : ℕ) (hj : j < rs.length) :
    (F.countTo (j+1) : ℝ) = (F.countTo j : ℝ) + countBit rs[j] (F.bit j) := by
  rw [countTo, dite_eq_left hj, Int.cast_add, countBit]
  split <;> simp

theorem count (F G : Walk rs)
    (h : ∀ j (hj : j < rs.length), above (F (j+1)) (G (j+1)) - above (F j) (G j) =
      countBit rs[j] (F.bit j) - countBit rs[j] (G.bit j)) :
    above F.z G.z - above (F 0) (G 0) = (F.K : ℝ) - G.K := by
  suffices ∀ j ≤ rs.length, above (F j) (G j) - above (F 0) (G 0) =
      (F.countTo j : ℝ) - G.countTo j from this _ le_rfl
  intro j hj
  induction j with
  | zero => simp [countTo]
  | succ j ih =>
    rw [F.count_succ j hj, G.count_succ j hj]
    linarith [ih (Nat.le_of_succ_le hj), h j hj]

def nil (x : ℝ) : Walk [] := ⟨fun _ => x, fun _ => false, by simp⟩

def cons (x : ℝ) (b : Bool) (F : Walk rs) (he : F 0 = x + a.step b) : Walk (a :: rs) where
  height | 0 => x | i+1 => F i
  bit | 0 => b | i+1 => F.bit i
  step := by
    rintro (_ | j) hj
    · exact he
    · exact F.step _ (Nat.lt_of_succ_lt_succ hj)

theorem legal_cons {b : Bool} {F : Walk rs} (he : F 0 = x + a.step b)
    (hx : InStrip x) (hf : F.Legal) : (cons x b F he).Legal := by
  rintro (_ | j) hj
  · exact hx
  · exact hf _ (Nat.le_of_succ_le_succ hj)

/-- A single rule on each row, taking down at equality. -/
def greedyBit (a : Row) (x : ℝ) := decide (x < a.mid)

theorem greedy_mono (a : Row) : TwoRefContext.NonIncreasing (greedyBit a) := by
  intro x y h
  simp only [greedyBit, decide_eq_true_eq]
  exact h.trans_lt

def fromStart : (rs : List Row) → (x : ℝ) → {F : Walk rs // F 0 = x}
  | [], x => ⟨nil x, rfl⟩
  | a :: rs, x =>
    let b := greedyBit a x
    let F := fromStart rs (x + a.step b)
    ⟨cons x b F.val F.property, rfl⟩

def forward (rs : List Row) (x : ℝ) := (fromStart rs x).val

theorem forward_start (rs : List Row) (x : ℝ) : forward rs x 0 = x := (fromStart rs x).property

theorem forward_bit (x : ℝ) (j : ℕ) (hj : j < rs.length) :
    (forward rs x).bit j = greedyBit rs[j] (forward rs x j) := by
  induction rs generalizing x j with
  | nil => simp at hj
  | cons a rs ih =>
    rw [forward, fromStart]
    cases j with
    | zero => rfl
    | succ j => exact ih _ j (Nat.lt_of_succ_lt_succ hj)

theorem forward_spec (hd : ∀ a ∈ rs, a.size ≤ Nval) (hx : InStrip x) :
    (forward rs x).Forward := by
  have allows (j : ℕ) (hj : j < rs.length) :
      Cuts.Allows rs[j].mid (forward rs x j) ((forward rs x).bit j) := by
    rw [forward_bit x j hj, greedyBit, Cuts.Allows]
    simp only [decide_eq_true_eq]
    split <;> linarith
  refine ⟨?_, allows⟩
  intro j hj
  induction j with
  | zero => rwa [forward_start]
  | succ j ih =>
    have hstep := Row.greedy (hd _ (List.getElem_mem hj)) (ih (Nat.le_of_succ_le hj))
    have h := allows j hj
    rw [(forward rs x).step j hj]
    cases e : (forward rs x).bit j <;> rw [e] at h
    · exact hstep.2 h
    · exact hstep.1 h

/-- One entire backward path is fixed by its endpoint, including ties. -/
def backward : (rs : List Row) → ℝ → Walk rs
  | [], y => nil y
  | a :: rs, y =>
    let G := backward rs y
    let b := decide (-a.mid ≤ G 0)
    cons (a := a) (G 0 - a.step b) b G (sub_add_cancel ..).symm

theorem backward_end (rs : List Row) (y : ℝ) : (backward rs y).z = y := by
  induction rs with
  | nil => rfl
  | cons a rs ih => rw [backward]; exact ih

theorem backward_spec (hd : ∀ a ∈ rs, a.size ≤ Nval) (hy : InStrip y) :
    (backward rs y).Backward := by
  induction rs with
  | nil => exact ⟨fun _ _ => hy, by simp⟩
  | cons a rs ih =>
    let G := backward rs y
    let b := decide (-a.mid ≤ G 0)
    have hG : G.Backward := ih (fun r hr => hd r (List.mem_cons_of_mem _ hr))
    have hg := Row.backward_greedy (hd a List.mem_cons_self) (hG.1 0 (Nat.zero_le _))
    have h : InStrip (G 0 - a.step b) ∧ Cuts.Allows (-a.mid) (G 0) (!b) := by
      by_cases e : -a.mid ≤ G 0
      · rw [show b = true from decide_eq_true e]
        exact ⟨hg.2 e, e⟩
      · rw [show b = false from decide_eq_false e]
        exact ⟨hg.1 (le_of_not_ge e), le_of_not_ge e⟩
    rw [backward]
    refine ⟨legal_cons _ h.1 hG.1, ?_⟩
    rintro (_ | j) hj
    · exact h.2
    · exact hG.2 _ (Nat.lt_of_succ_lt_succ hj)
end Walk

namespace TwoRefContext
variable {C : TwoRefContext} {B : C.BlockContext} {t u r y x : ℝ}

namespace BlockContext
variable (B : C.BlockContext)

theorem rows_size (a : Row) (ha : a ∈ B.blockRows) : a.size ≤ Nval :=
  (C.normalized.sizes a (List.mem_append_left _
    (List.mem_of_mem_take (List.mem_of_mem_drop ha)))).2

def runBlockGreedy (x : ℝ) := Walk.forward B.blockRows x
def runBlockBackward (y : ℝ) := Walk.backward B.blockRows y

theorem greedy_start (x : ℝ) : B.runBlockGreedy x 0 = x := Walk.forward_start _ _
theorem greedy_spec (hx : InStrip x) : (B.runBlockGreedy x).Forward :=
  Walk.forward_spec B.rows_size hx
theorem backward_end (y : ℝ) : (B.runBlockBackward y).z = y := Walk.backward_end _ _
theorem backward_spec (hy : InStrip y) : (B.runBlockBackward y).Backward :=
  Walk.backward_spec B.rows_size hy

/-- Deterministic forward path from a projected entrance. -/
def trackPath (t : ℝ) := B.runBlockGreedy (B.entMark.projection t)

theorem track_start (t : ℝ) : B.trackPath t 0 = B.entMark.projection t := B.greedy_start _
theorem track_prefix (ht : Mesh t) : C.Prefix B.entVertex t (B.trackPath t 0) := by
  rw [B.track_start]; exact B.entMark.prefix_projection ht
theorem track_spec (ht : Mesh t) : (B.trackPath t).Forward :=
  B.greedy_spec (B.entMark.prefix_projection ht).2

theorem count_greedy {F G : Walk B.blockRows} (hf : F.Forward) (hg : G.Backward)
    (gap : ∀ j ≤ B.blockRows.length, hStar < |F j - G j|) :
    above F.z G.z - above (F 0) (G 0) = (F.K : ℝ) - G.K := by
  apply Walk.count
  intro j hj
  have g := hg.2 j hj
  have hz := hg.1 (j+1) hj
  have h := gap (j+1) hj
  rw [G.step j hj] at g hz h ⊢
  rw [F.step j hj] at h ⊢
  exact greedy_cross (B.rows_unmarked _ (List.getElem_mem hj)) (hf.1 _ hj.le) hz
    (hf.2 _ hj) g (gap j hj.le) h

end BlockContext

/-! ### Two joins with an arbitrary tail, and shared backward tests -/

namespace ExitInversion
variable (E : ExitInversion B)

/-- Equation (18) at one vertex. No compatibility between the two
strip segments, or between different choices of test, is required. -/
theorem segment_gap (h : TestAt E.Cphase t u r) (s : Bool)
    (hp : C.Prefix B.entVertex t x) {j : ℕ} {p q : ℝ}
    (hf : Strip (B.blockRows.take j) x p) (hg : Strip (B.blockRows.drop j) q y) :
    Qval - E.lam u s - |y - yTest r s| < |p - q| := by
  obtain ⟨v, Y, _, hv, hY⟩ := E.usable h s
  have he : C.body = (C.body.take B.entVertex ++ B.blockRows.take j) ++
      B.blockRows.drop j ++ C.body.drop B.exitVertex := by
    rw [List.append_assoc (C.body.take _) (B.blockRows.take _), List.take_append_drop]
    exact B.split_body
  have hd := C.splice_two he (hp.append hf).bridge hg hv
  have hh := abs_sub_le y (yTest r s) v
  rw [abs_sub_comm (yTest r s) v] at hh
  linarith

theorem fixed_gap (h : TestAt E.Cphase t u r) (s : Bool)
    {F G : Walk B.blockRows} (hp : C.Prefix B.entVertex t (F 0))
    (hf : F.Legal) (hg : G.Legal) (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - E.lam u s - |G.z - yTest r s| < |F j - G j| :=
  E.segment_gap h s hp ((F.path hf).take j hj) ((G.path hg).drop j hj)

/-- Equation (19) for any two greedy paths with the indicated orientations. -/
theorem backward_test (h : TestAt E.Cphase t u r) (s : Bool)
    {F G : Walk B.blockRows} (hp : C.Prefix B.entVertex t (F 0))
    (hf : F.Forward) (hg : G.Backward) (hl : E.lam u s + |G.z - yTest r s| ≤ Tval / 2) :
    above F.z G.z - above (F 0) (G 0) = (F.K : ℝ) - G.K := by
  apply B.count_greedy hf hg
  intro j hj
  linarith [E.fixed_gap h s hp hf.1 hg.1 j hj]

/-- The path on the right is a function of y alone. -/
theorem shared_test (h : TestAt E.Cphase t u r) (s : Bool) (hy : InStrip y)
    (hl : E.lam u s + |y - yTest r s| ≤ Tval / 2) :
    above (B.trackPath t).z y - above (B.entMark.projection t) (B.runBlockBackward y 0) =
      ((B.trackPath t).K : ℝ) - (B.runBlockBackward y).K := by
  have he := E.backward_test h s (B.track_prefix h.mesh) (B.track_spec h.mesh)
    (B.backward_spec hy) (by rwa [B.backward_end])
  rwa [B.backward_end, B.track_start] at he

theorem forward_gap {v : ℝ} (h : TestAt E.Cphase t u r) (s : Bool) (hv : Mesh v)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - E.lam u s - |(B.trackPath v).z - yTest r s| <
      |B.trackPath t j - B.trackPath v j| :=
  E.fixed_gap h s (B.track_prefix h.mesh) (B.track_spec h.mesh).1 (B.track_spec hv).1 j hj

/-- The empty final segment makes a test at the exit itself. -/
theorem end_gap (h : TestAt E.Cphase t u r) (s : Bool) :
    Qval - E.lam u s < |(B.trackPath t).z - yTest r s| := by
  have hy : InStrip (yTest r s) := by
    unfold InStrip; linarith [(test_margin h.bound s).1.2]
  have e := E.segment_gap h s (B.track_prefix h.mesh)
    (((B.trackPath t).path (B.track_spec h.mesh).1).take B.blockRows.length le_rfl)
    (y := yTest r s) (q := yTest r s) (by rw [List.drop_length]; exact .nil hy)
  rw [sub_self, abs_zero, sub_zero] at e
  exact e

end ExitInversion

/-! ### Propagation for the common forward rule -/

namespace BlockContext
variable (B : C.BlockContext) {v L : ℝ}

theorem forward_upper (ht : Mesh t) (hv : Mesh v) (hL : L ≤ Qval)
    (hl : ∀ j ≤ B.blockRows.length, L < |B.trackPath t j - B.trackPath v j|)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    |B.trackPath t j - B.trackPath v j| < Nval - L := by
  induction j with
  | zero =>
    rw [B.track_start, B.track_start]
    linarith [B.entrance_distance ht hv, B.entrance_width.2]
  | succ j ih =>
    rw [(B.trackPath t).step j hj, (B.trackPath v).step j hj]
    unfold trackPath runBlockGreedy
    rw [Walk.forward_bit _ j hj, Walk.forward_bit _ j hj]
    exact joint_step_bound (B.rows_size _ (List.getElem_mem hj)) (Walk.greedy_mono _)
      (hl j (Nat.le_of_succ_le hj)) (ih (Nat.le_of_succ_le hj))

def CountIdentity (t v : ℝ) : Prop :=
  above (B.trackPath t).z (B.trackPath v).z -
    above (B.entMark.projection t) (B.entMark.projection v) =
      ((B.trackPath t).K : ℝ) - (B.trackPath v).K

/-- General form of (12) on projected forward paths, including subedges. -/
theorem forward_compare (ht : Mesh t) (hv : Mesh v)
    (hl : ∀ j ≤ B.blockRows.length, hStar < |B.trackPath t j - B.trackPath v j|) :
    (∀ j ≤ B.blockRows.length, |B.trackPath t j - B.trackPath v j| < Nval - hStar) ∧
      B.CountIdentity t v := by
  have hu := B.forward_upper ht hv (by norm_num [hStar, Qval]) hl
  refine ⟨hu, ?_⟩
  rw [CountIdentity, ← B.track_start t, ← B.track_start v]
  apply Walk.count
  intro j hj
  have h := hl (j+1) hj
  rw [(B.trackPath t).step j hj, (B.trackPath v).step j hj] at h ⊢
  exact forward_cross (B.rows_unmarked _ (List.getElem_mem hj)) (hl j hj.le) h (hu j hj.le)
    ⟨_, Walk.greedy_mono _, Walk.forward_bit _ j hj, Walk.forward_bit _ j hj⟩

end BlockContext

/-- The test version used for the extra forward comparisons in §8. -/
theorem ExitInversion.forward_comparison (E : ExitInversion B) {v : ℝ}
    (h : TestAt E.Cphase t u r) (s : Bool) (hv : Mesh v)
    (hl : E.lam u s + |(B.trackPath v).z - yTest r s| ≤ Tval / 2) :
    (∀ j ≤ B.blockRows.length, hStar < |B.trackPath t j - B.trackPath v j| ∧
      |B.trackPath t j - B.trackPath v j| < Nval - hStar) ∧ B.CountIdentity t v := by
  have hlow (j : ℕ) (hj : j ≤ B.blockRows.length) :
      hStar < |B.trackPath t j - B.trackPath v j| := by linarith [E.forward_gap h s hv j hj]
  obtain ⟨hu, he⟩ := B.forward_compare h.mesh hv hlow
  exact ⟨fun j hj => ⟨hlow j hj, hu j hj⟩, he⟩

/-! ### Fixed data for the grid -/

structure ExitData (B : C.BlockContext) where
  inv : ExitInversion B
  grid : EvenGrid inv.Cphase

theorem BlockContext.exit_data (B : C.BlockContext) : Nonempty (ExitData B) := by
  obtain ⟨E⟩ := B.exit_inversion
  obtain ⟨G⟩ := even_grid E.Cphase
  exact ⟨E, G⟩

/-! ### The two disjoint flags -/

/-- The geometric description of the outer alternative in (20). -/
def OuterAt (r z β : ℝ) : Prop :=
  z = sgn r * (-Hval + β) ∧ 0 ≤ β ∧ β ≤ |r| + ellVal

theorem OuterAt.separation {r z β : ℝ} (h : OuterAt r z β)
    (hr : 142 ≤ |r|) (hu : |r| ≤ Qval - 142) :
    ellVal < |z - r| ∧ sgn z = -sgn r := by
  obtain ⟨he, _, hb⟩ := h
  rcases le_abs.mp hr with hp | hn
  · have hp' : 0 < r := by linarith
    rw [sgn_pos hp', one_mul] at he
    rw [abs_of_pos hp'] at hb hu
    have hz : z < 0 := by linarith
    rw [sgn_pos hp', sgn_neg hz, abs_of_neg (by linarith)]
    exact ⟨by linarith, rfl⟩
  · have hn' : r < 0 := by linarith
    rw [sgn_neg hn', neg_one_mul] at he
    rw [abs_of_neg hn'] at hb hu
    have hz : 0 < z := by linarith
    rw [sgn_neg hn', sgn_pos hz, neg_neg, abs_of_pos (by linarith)]
    exact ⟨by linarith, rfl⟩

private theorem outer_of_tests {r z : ℝ} (hr : 142 ≤ |r|) (hr' : |r| ≤ Qval - 142) (hz : InStrip z)
    (hl : Qval - ellVal < |z - (r - Qval)|)
    (hu : Qval - ellVal < |z - (r + Qval)|)
    (hn : ellVal < |z - r|) : OuterAt r z (Hval - |z|) := by
  have h := hz.bounds
  rw [abs_le] at hr'
  rcases le_abs.mp hr with hp | hm
  · have hp' : 0 < r := by linarith
    have he : z < r - Hval + ellVal := by
      rcases lt_abs.mp hl with l | l <;> rcases lt_abs.mp hu with u | u <;>
        rcases lt_abs.mp hn with n | n <;> linarith
    have hz' : z < 0 := by linarith
    rw [OuterAt, sgn_pos hp', one_mul, abs_of_pos hp', abs_of_neg hz']
    exact ⟨by ring, by linarith, by linarith⟩
  · have hm' : r < 0 := by linarith
    have he : r + Hval - ellVal < z := by
      rcases lt_abs.mp hl with l | l <;> rcases lt_abs.mp hu with u | u <;>
        rcases lt_abs.mp hn with n | n <;> linarith
    have hz' : 0 < z := by linarith
    rw [OuterAt, sgn_neg hm', neg_one_mul, abs_of_neg hm', abs_of_pos hz']
    exact ⟨by ring, by linarith, by linarith⟩

end TwoRefContext

namespace TwoRefContext.ExitData
variable {C : TwoRefContext} {B : C.BlockContext} {y : ℝ}
variable (D : ExitData B) (i : EvenIdx)

abbrev theta := D.grid.theta
abbrev gamma := D.inv.gamma
abbrev Bval := D.grid.Bval
abbrev t := D.grid.t
abbrev A := D.grid.A
def F := B.trackPath (D.t i)
def x := B.entMark.projection (D.t i)
def z := (D.F i).z
def K : ℤ := (D.F i).K
def lam (s : Bool) := D.inv.lam (D.t (i+13)) s
def o := decide (ellVal < |D.z i - D.Bval i|)
def beta := Hval - |D.z i|
def outerSide := decide (D.Bval i < 0)

theorem test : TestAt D.inv.Cphase (D.t i) (D.t (i+13)) (D.Bval i) := D.grid.test i
theorem mesh : Mesh (D.t i) := (D.test i).mesh
theorem inner : InnerMesh (D.t i) := (D.test i).inner
theorem bounds : 142 ≤ D.A i ∧ D.A i ≤ Qval - 142 := D.grid.bounds i
theorem anti_A : D.A i + D.A (i+13) = Qval := D.grid.anti_A i
theorem anti_B :
    (0 < D.Bval i ∧ D.Bval (i+13) = D.Bval i - Qval) ∨
    (D.Bval i < 0 ∧ D.Bval (i+13) = D.Bval i + Qval) := D.grid.anti_B i

theorem lam_bounds (s : Bool) : ellGVal ≤ D.lam i s ∧ D.lam i s ≤ ellVal :=
  D.inv.lam_bounds _ _
theorem start : D.F i 0 = D.x i := B.track_start _
theorem mem : InStrip (D.z i) := (B.track_spec (D.mesh i)).1 _ le_rfl
theorem backward_gap (s : Bool) (hy : InStrip y) (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - D.lam i s - |y - yTest (D.Bval i) s| <
      |D.F i j - B.runBlockBackward y j| := by
  have h := D.inv.fixed_gap (D.test i) s (B.track_prefix (D.mesh i)) (B.track_spec (D.mesh i)).1
    (B.backward_spec hy).1 j hj
  rw [B.backward_end] at h
  exact h

theorem backward_test (s : Bool) (hy : InStrip y)
    (hl : D.lam i s + |y - yTest (D.Bval i) s| ≤ Tval / 2) :
    above (D.z i) y - above (D.x i) (B.runBlockBackward y 0) =
      (D.K i : ℝ) - (B.runBlockBackward y).K :=
  D.inv.shared_test (D.test i) s hy hl

theorem forward_gap (s : Bool) (m : EvenIdx) (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - D.lam i s - |D.z m - yTest (D.Bval i) s| < |D.F i j - D.F m j| :=
  D.inv.forward_gap (D.test i) s (D.mesh m) j hj

theorem end_gap (s : Bool) : Qval - D.lam i s < |D.z i - yTest (D.Bval i) s| :=
  D.inv.end_gap (D.test i) s

theorem central_iff : D.o i = false ↔ |D.z i - D.Bval i| ≤ ellVal := by
  simp [o]

theorem outer (h : D.o i = true) : OuterAt (D.Bval i) (D.z i) (D.beta i) := by
  have hn : ellVal < |D.z i - D.Bval i| := of_decide_eq_true h
  refine outer_of_tests (D.bounds i).1 (D.bounds i).2 (D.mem i) ?_ ?_ hn
  · exact lt_of_le_of_lt (sub_le_sub_left (D.lam_bounds i false).2 _) (D.end_gap i false)
  · exact lt_of_le_of_lt (sub_le_sub_left (D.lam_bounds i true).2 _) (D.end_gap i true)

theorem outer_iff : D.o i = true ↔ ∃ β, OuterAt (D.Bval i) (D.z i) β := by
  constructor
  · exact fun h => ⟨_, D.outer i h⟩
  · rintro ⟨β, h⟩
    exact decide_eq_true (h.separation (D.bounds i).1 (D.bounds i).2).1

/-- Equation (20), with the sign at the exit on each branch. -/
theorem flags :
    (D.o i = false ∧ |D.z i - D.Bval i| ≤ ellVal ∧ sgn (D.z i) = sgn (D.Bval i)) ∨
    (D.o i = true ∧ OuterAt (D.Bval i) (D.z i) (D.beta i) ∧
      sgn (D.z i) = -sgn (D.Bval i)) := by
  cases h : D.o i
  · have hd := (D.central_iff i).mp h
    refine .inl ⟨rfl, hd, ?_⟩
    have he := abs_le.mp hd
    rcases D.anti_B i with ⟨hp, _⟩ | ⟨hn, _⟩
    · have h₀ := (D.grid.bounds i).1
      rw [abs_of_pos hp] at h₀
      rw [sgn_pos hp, sgn_pos (by linarith : 0 < D.z i)]
    · have h₀ := (D.grid.bounds i).1
      rw [abs_of_neg hn] at h₀
      rw [sgn_neg hn, sgn_neg (by linarith : D.z i < 0)]
  · have ho := D.outer i h
    exact .inr ⟨rfl, ho, (ho.separation (D.bounds i).1 (D.bounds i).2).2⟩


/-! ### Antipodal pairs

Test the outer end of i from its partner. Propagating the upper bound
for this single directed comparison gives a deficit estimate. It implies
both the sharper bound and the coarse two-sided comparison. -/

theorem outerSide_sign : dir (D.outerSide i) = -sgn (D.Bval i) := by
  rcases D.anti_B i with ⟨hp, _⟩ | ⟨hn, _⟩
  · rw [outerSide, decide_eq_false hp.not_gt, sgn_pos hp]; rfl
  · rw [outerSide, decide_eq_true hn, sgn_neg hn, neg_neg]; rfl

theorem outerSide_iff (s : Bool) : s = D.outerSide i ↔ dir s = -sgn (D.Bval i) := by
  rw [← D.outerSide_sign]
  cases s <;> cases D.outerSide i <;> norm_num [dir]

theorem anti_signs : sgn (D.t i) = D.gamma ∨ sgn (D.t (i+13)) = D.gamma := by
  have h := D.test i
  rcases antipode_signs h.mesh.1 h.other.1 h.dist with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · rw [sgn_pos hp, sgn_neg hn]
    exact D.inv.gamma_cases.imp Eq.symm Eq.symm
  · rw [sgn_neg hn, sgn_pos hp]
    exact D.inv.gamma_cases.symm.imp Eq.symm Eq.symm

theorem lam_pair (s : Bool) :
    D.lam (i+13) s + 2 * D.lam i s ≤ if dir s = D.gamma then 273 else 373 := by
  have hi := D.lam_bounds i s
  have hj := D.lam_bounds (i+13) s
  have red_i (h : dir s = D.gamma ∨ sgn (D.t (i+13)) = D.gamma) :
      D.lam i s = ellGVal := by rw [lam, ExitInversion.lam, ite_eq_left h]
  have red_j (h : dir s = D.gamma ∨ sgn (D.t i) = D.gamma) :
      D.lam (i+13) s = ellGVal := by
    rw [lam, even_antipode_twice, ExitInversion.lam, ite_eq_left h]
  split
  next h => linarith [red_i (.inl h), red_j (.inl h)]
  next =>
    rcases D.anti_signs i with h | h
    · linarith [red_j (.inr h)]
    · linarith [red_i (.inr h)]

theorem beta_bounds (hi : D.o i = true) :
    0 ≤ D.beta i ∧ D.beta i ≤ D.A i + ellVal := (D.outer i hi).2

theorem outer_tests (hi : D.o i = true) :
    |D.z i - yTest (D.Bval i) (D.outerSide i)| = Qval + D.A i - D.beta i ∧
    |D.z i - yTest (D.Bval (i+13)) (D.outerSide i)| = |D.beta i - D.A i| := by
  have hz := (D.outer i hi).1
  have hb := (D.outer i hi).2.2
  change |D.z i - _| = Qval + |D.Bval i| - D.beta i ∧
    |D.z i - _| = |D.beta i - (|D.Bval i|)|
  rcases D.anti_B i with ⟨hp, he⟩ | ⟨hn, he⟩
  · rw [sgn_pos hp, one_mul] at hz
    rw [abs_of_pos hp] at hb
    rw [hz, he, outerSide, decide_eq_false hp.not_gt, abs_of_pos hp]
    simp only [yTest, Bool.false_eq_true, ite_false]
    constructor
    · rw [abs_of_neg (by linarith)]; linarith
    · congr 1; linarith
  · rw [sgn_neg hn, neg_one_mul] at hz
    rw [abs_of_neg hn] at hb
    rw [hz, he, outerSide, decide_eq_true hn, abs_of_neg hn]
    simp only [yTest, ite_true]
    constructor
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [← abs_neg (D.beta i - -D.Bval i)]
      congr 1; linarith

theorem outer_excess (hi : D.o i = true) :
    D.beta i - D.A i < D.lam i (D.outerSide i) := by
  have h := D.end_gap i (D.outerSide i)
  rw [(D.outer_tests i hi).1] at h
  linarith

theorem outer_end_distance (hi : D.o i = true) (hj : D.o (i+13) = true) :
    |D.z (i+13) - D.z i| = Nval - D.beta i - D.beta (i+13) := by
  have hsum : D.beta i + D.beta (i+13) < Nval := by
    linarith [D.beta_bounds i hi, D.beta_bounds (i+13) hj, D.anti_A i]
  have hr := abs_le.mp (D.grid.bounds i).2
  rw [(D.outer i hi).1, (D.outer (i+13) hj).1]
  rcases D.anti_B i with ⟨hp, he⟩ | ⟨hn, he⟩
  · have hn : D.Bval (i+13) < 0 := by linarith
    rw [sgn_pos hp, sgn_neg hn, one_mul, neg_one_mul, abs_of_pos (by linarith)]
    linarith
  · have hp : 0 < D.Bval (i+13) := by linarith
    rw [sgn_neg hn, sgn_pos hp, one_mul, neg_one_mul, abs_of_neg (by linarith)]
    linarith

theorem outer_lower (hi : D.o i = true) (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - D.lam (i+13) (D.outerSide i) - |D.beta i - D.A i| <
      |D.F (i+13) j - D.F i j| := by
  have h := D.forward_gap (i+13) (D.outerSide i) i j hj
  rwa [(D.outer_tests i hi).2] at h

theorem outer_level (hi : D.o i = true) :
    1 ≤ Qval - D.lam (i+13) (D.outerSide i) - |D.beta i - D.A i| ∧
    Qval - D.lam (i+13) (D.outerSide i) - |D.beta i - D.A i| ≤ Qval := by
  have hd : |D.beta i - D.A i| ≤ Qval - 142 := by
    rw [abs_le]
    constructor <;> linarith [D.beta_bounds i hi, D.bounds i]
  constructor <;> linarith [D.lam_bounds (i+13) (D.outerSide i), abs_nonneg (D.beta i - D.A i)]

theorem outer_deficit (hi : D.o i = true) (hj : D.o (i+13) = true) :
    D.A (i+13) - D.beta (i+13) <
      D.lam (i+13) (D.outerSide i) + (D.beta i - D.A i) + |D.beta i - D.A i| := by
  let L := Qval - D.lam (i+13) (D.outerSide i) - |D.beta i - D.A i|
  have hu : |D.z (i+13) - D.z i| < Nval - L :=
    B.forward_upper (D.mesh (i+13)) (D.mesh i) (D.outer_level i hi).2 (D.outer_lower i hi) _ le_rfl
  rw [D.outer_end_distance i hi hj] at hu
  unfold L at hu
  linarith [D.anti_A i]

/-- The directed estimate of §6, with s the sign of the ideal test.
The two different reduced losses use opposite *label* signs. -/
theorem sharper_outer_pair (hi : D.o i = true) (hj : D.o (i+13) = true)
    (s : Bool) (hs : dir s = -sgn (D.Bval i)) :
    |D.beta (i+13) - D.A (i+13)| ≤ D.lam (i+13) s + 2 * D.lam i s ∧
    D.lam (i+13) s + 2 * D.lam i s ≤ if dir s = D.gamma then 273 else 373 := by
  refine ⟨?_, D.lam_pair i s⟩
  rw [(D.outerSide_iff i s).mpr hs, abs_le]
  have hi' := D.lam_bounds i (D.outerSide i)
  have hj' := D.lam_bounds (i+13) (D.outerSide i)
  constructor
  · have hd := D.outer_deficit i hi hj
    rcases abs_choice (D.beta i - D.A i) with he | he <;>
      rw [he] at hd <;> linarith [D.outer_excess i hi]
  · linarith [D.beta_bounds (i+13) hj]

private theorem central_gap (hi : D.o i = false) (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - 2 * ellVal < |D.F i j - D.F (i+13) j| := by
  obtain ⟨s, he⟩ : ∃ s, yTest (D.Bval (i+13)) s = D.Bval i := by
    rcases D.anti_B i with ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨true, by rw [h]; exact sub_add_cancel ..⟩
    · exact ⟨false, by rw [h]; exact add_sub_cancel_right ..⟩
  have h := D.forward_gap (i+13) s i j hj
  rw [he, abs_sub_comm (D.F (i+13) j)] at h
  linarith [D.lam_bounds (i+13) s, (D.central_iff i).mp hi]

private theorem close_outer_gap (hi : D.o i = true) (hd : |D.beta i - D.A i| ≤ ellVal)
    (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - 2 * ellVal < |D.F i j - D.F (i+13) j| := by
  rw [abs_sub_comm]
  linarith [D.outer_lower i hi j hj, D.lam_bounds (i+13) (D.outerSide i)]

/-- If i has a deficit, its two signed terms in `outer_deficit` cancel,
so the partner is within ℓ. Otherwise i itself is within ℓ. -/
theorem antipodal_gap (j : ℕ) (hj : j ≤ B.blockRows.length) :
    Qval - 2 * ellVal < |D.F i j - D.F (i+13) j| := by
  cases hi : D.o i
  · exact D.central_gap i hi j hj
  cases hm : D.o (i+13)
  · have h := D.central_gap (i+13) hm j hj
    rwa [even_antipode_twice, abs_sub_comm] at h
  rcases le_total (D.A i) (D.beta i) with he | he
  · apply D.close_outer_gap i hi _ j hj
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    linarith [D.beta_bounds i hi]
  · have hd := D.outer_deficit i hi hm
    rw [abs_of_nonpos (sub_nonpos.mpr he)] at hd
    have hc : |D.beta (i+13) - D.A (i+13)| ≤ ellVal := by
      rw [abs_le]
      constructor <;> linarith [D.lam_bounds (i+13) (D.outerSide i), D.beta_bounds (i+13) hm]
    have h := D.close_outer_gap (i+13) hm hc j hj
    rwa [even_antipode_twice, abs_sub_comm] at h

/-- Both strict gaps and the telescoped count identity for exact antipodes. -/
theorem antipodal_comparison :
    (∀ j ≤ B.blockRows.length, Qval - 2 * ellVal < |D.F i j - D.F (i+13) j| ∧
      |D.F i j - D.F (i+13) j| < Nval - hStar) ∧
    above (D.z i) (D.z (i+13)) - above (D.x i) (D.x (i+13)) =
      (D.K i : ℝ) - D.K (i+13) := by
  have hh : hStar < Qval - 2 * ellVal := by norm_num [hStar, Qval, ellVal]
  obtain ⟨hu, hc⟩ := B.forward_compare (D.mesh i) (D.mesh (i+13))
    (fun j hj => hh.trans (D.antipodal_gap i j hj))
  exact ⟨fun j hj => ⟨D.antipodal_gap i j hj, hu j hj⟩, hc⟩

end TwoRefContext.ExitData
end C95
