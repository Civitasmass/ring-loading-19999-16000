module

public import C95.Sec3_4_Lift

/-! §5. Descent counts on the tracked vertices and exclusion of a large exit.
The choice of a reflected argument never changes the common threshold. -/
@[expose] public section
noncomputable section

namespace C95

/-- Contribution to J of the directed edge from height p to height z. -/
def longDelta (w p z : ℝ) : ℝ :=
  if w < z - p then 1 else if w < p - z then -1 else 0

def descents (X : ℝ → ℝ) (pos : Bool) : ℝ :=
  ∑ j, above (X (oddCycle pos j)) (X (oddCycle pos (cycNext j)))

def J (w : ℝ) (X : ℝ → ℝ) (pos : Bool) : ℝ :=
  ∑ j, longDelta w (X (oddCycle pos j)) (X (oddCycle pos (cycNext j)))

theorem short_delta {w p z : ℝ} (h : |p - z| ≤ w) : longDelta w p z = 0 := by
  rw [abs_le] at h
  rw [longDelta, ite_eq_right (by linarith), ite_eq_right (by linarith)]

theorem J_exception (w : ℝ) (X : ℝ → ℝ) (pos : Bool)
    (h : ∀ s t, Mesh s → Mesh t → Across s t → |X s - X t| ≤ w) :
    J w X pos = longDelta w (X (oddCycle pos 0)) (X (oddCycle pos (cycNext 0))) := by
  apply Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
  intro i _ hi
  exact short_delta (h _ _ (odd_mesh _ _) (odd_mesh _ _) (odd_across pos hi))

/-- Identify the integer part from an open fundamental interval. -/
theorem edge_count {p z w r : ℝ} (hw : 0 < w) (hr : 0 < r ∧ r < w)
    (hd : |z - p| ≤ 2 * w) (hm : ModW w (z - p) r) :
    z - p = r + (longDelta w p z - above p z) * w := by
  obtain ⟨m, e⟩ := hm
  rw [abs_le] at hd
  have ml : -3 < (m : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hw.le
    linarith
  have mu : (m : ℝ) < 2 := by
    apply lt_of_mul_lt_mul_right _ hw.le
    linarith
  have hl : -3 < m := by exact_mod_cast ml
  have hu : m < 2 := by exact_mod_cast mu
  unfold longDelta above Cuts.ind
  rcases (show m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 by omega) with h | h | h | h <;>
    rw [h] at e <;> norm_num at e <;> split_ifs <;> linarith

namespace TwoRefContext
variable {C : TwoRefContext} {t s : ℝ}

namespace RowMark
variable (R : C.RowMark)

theorem width_error : |R.row.size - W R.row| ≤ 40 := by
  have h := R.tau_gt
  unfold W k
  rcases le_total 0 (tau R.row) with e | e
  · rw [abs_of_nonneg e, abs_le]; unfold tau; constructor <;> linarith
  · rw [abs_of_nonpos e, abs_le]; unfold tau at *; constructor <;> linarith

theorem input_error (t : ℝ) :
    ∃ e : ℝ, |e - R.row.u| ≤ 40 ∧ ModW (W R.row) (R.input t - e) (R.V t) := by
  have he := abs_le.mp R.width_error
  have hm := (R.V_mod t).symm
  rw [x, projVal] at hm
  cases h : projBit R.row (R.input t) <;> rw [h] at hm
  · refine ⟨R.row.u, by simp, ModW.trans ?_ hm⟩
    exact ⟨0, by rw [Row.step_down, Int.cast_zero, zero_mul]; ring⟩
  · refine ⟨R.row.u - (R.row.size - W R.row), abs_le.mpr ⟨by linarith, by linarith⟩,
      ModW.trans ?_ hm⟩
    exact ⟨-1, by rw [Row.step_up, Int.cast_neg, Int.cast_one, Row.size]; ring⟩

theorem output_error (t : ℝ) :
    ∃ e : ℝ, |e - 0| ≤ 40 ∧ ModW (W R.row) (R.output t - e) (R.V t) := by
  have he := abs_le.mp R.width_error
  have hm := (R.V_mod t).symm
  rw [x, projVal] at hm
  have eq : R.output t = R.input t + R.row.step (C.rule R.idx R.hi (R.input t)) :=
    C.height_step R.hi t
  rw [eq]
  cases h : projBit R.row (R.input t) <;> rw [h] at hm <;>
    cases C.rule R.idx R.hi (R.input t)
  · exact ⟨0, by norm_num, by rw [sub_zero]; exact hm⟩
  · refine ⟨R.row.size - W R.row, by rw [sub_zero]; exact R.width_error, ModW.trans ?_ hm⟩
    exact ⟨1, by rw [Row.step_up, Row.step_down, Int.cast_one, Row.size]; ring⟩
  · refine ⟨W R.row - R.row.size, abs_le.mpr ⟨by linarith, by linarith⟩, ModW.trans ?_ hm⟩
    exact ⟨-1, by rw [Row.step_up, Row.step_down, Int.cast_neg, Int.cast_one, Row.size]; ring⟩
  · exact ⟨0, by norm_num, by rw [sub_zero]; exact hm⟩

def raw (s t : ℝ) := R.V t - R.V s + (wrapBit s t : ℝ) * R.markSign * W R.row

theorem across_error (hs : Mesh s) (ht : Mesh t) (h : Across s t) :
    |R.raw s t - R.markSign * W R.row / 2| ≤ 1 + liftErr R.row false := by
  rcases h with ⟨a, b, e⟩ | ⟨a, b, e⟩
  · have l := Half.of_pos hs a
    have r := Half.of_neg ht b
    have d : |s - (t + Qval)| = 1 := by rw [abs_of_pos (by linarith)]; linarith
    have h' := R.nearby (.full l) (.full r) (by rw [d]; norm_num [Qval])
    rw [d, abs_sub_comm] at h'
    rw [raw, R.V_pos l, V, ite_eq_right b.not_gt, wrapBit, ite_eq_left ⟨a, b⟩,
      Int.cast_one, one_mul, show R.G (t + Qval) - R.markSign * W R.row / 2 - R.F s+
        R.markSign * W R.row - R.markSign * W R.row / 2 = R.G (t + Qval) - R.F s by ring]
    exact h'
  · have l := Half.of_neg hs a
    have r := Half.of_pos ht b
    have d : |t - (s + Qval)| = 1 := by rw [abs_of_neg (by linarith)]; linarith
    have h' := R.nearby (.full r) (.full l) (by rw [d]; norm_num [Qval])
    rw [d] at h'
    rw [raw, R.V_pos r, V, ite_eq_right a.not_gt, wrapBit, ite_eq_right (by simp [a.not_gt]),
      Int.cast_zero, zero_mul, zero_mul, add_zero,
      show R.F t - (R.G (s + Qval) - R.markSign * W R.row / 2) - R.markSign * W R.row / 2 =
        R.F t - R.G (s + Qval) by ring]
    exact h'

theorem raw_exception (pos : Bool) :
    R.raw (oddCycle pos 0) (oddCycle pos (cycNext 0)) = R.inc pos 2 (Qval - 2) := by
  obtain ⟨a, b, c, d⟩ := odd_exception
  unfold posCycle at a b
  unfold negCycle at c d
  cases pos
  · rw [c, d, show -Qval + 2 = 2 - Qval by ring, show (-2 : ℝ) = Qval - 2 - Qval by ring,
      raw, R.V_neg .right, R.V_neg .left, wrapBit, ite_eq_right (by norm_num [Qval])]
    simp [inc, lift]
  · rw [a, b, raw, R.V_pos .left, R.V_pos .right, wrapBit, ite_eq_right (by norm_num [Qval])]
    simp [inc, lift]

theorem raw_margin (pos : Bool) (j : OddIdx) :
    let r := R.raw (oddCycle pos j) (oddCycle pos (cycNext j))
    (R.markSign = 1 ∧ 331 ≤ r ∧ r ≤ W R.row - 331) ∨
    (R.markSign = -1 ∧ 331 ≤ -r ∧ -r ≤ W R.row - 331) := by
  dsimp only
  by_cases h : j = 0
  · subst j
    rw [R.raw_exception]
    have hl := R.outer_margin pos
    have hu : |R.inc pos 2 (Qval - 2)| ≤ W R.row - 331 := by
      apply (R.lift_bound pos (.full .right) (.full .left)).trans
      unfold W liftErr
      norm_num [Qval, Hval, loss]
      linarith
    rw [abs_le] at hu
    rcases R.sign_cases with e | e
    · rw [e, one_mul] at hl; exact .inl ⟨e, hl, hu.2⟩
    · rw [e, neg_one_mul] at hl; exact .inr ⟨e, hl, by linarith⟩
  have he := abs_le.mp (R.across_error (odd_mesh _ _) (odd_mesh _ _) (odd_across pos h))
  unfold W liftErr at *
  have hl : loss false = 9 := rfl
  rcases R.sign_cases with hσ | hσ
  · rw [hσ, one_mul] at he
    exact .inl ⟨hσ, by linarith, by linarith⟩
  · rw [hσ, neg_one_mul] at he
    exact .inr ⟨hσ, by linarith, by linarith⟩
end RowMark

namespace Mark
variable (m : C.Mark)

def vertex (post : Bool) := if post then m.after else m.before
def actual (post : Bool) := C.height (m.vertex post)
def correction := if m.sign = 1 then (0 : ℝ) else m.width
def advance (s t : ℝ) :=
  m.liftAt t - m.liftAt s + (wrapBit s t : ℝ) * m.sign * m.width + m.correction

theorem sign_cases : m.sign = 1 ∨ m.sign = -1 := by
  cases m with
  | init => exact .inl rfl
  | final => exact .inr rfl
  | row i hi hm => exact (RowMark.mk (C := C) i hi hm).sign_cases

theorem width_ge : Hval ≤ m.width := by
  cases m with
  | init | final => exact le_rfl
  | row i hi hm => exact le_add_of_nonneg_right (abs_nonneg _)

theorem vertex_le (post : Bool) : m.vertex post ≤ C.n := by
  cases post
  · exact m.before_le
  · exact m.after_le

theorem advance_margin (pos : Bool) (i : OddIdx) :
    331 ≤ m.advance (oddCycle pos i) (oddCycle pos (cycNext i)) ∧
    m.advance (oddCycle pos i) (oddCycle pos (cycNext i)) ≤ m.width - 331 := by
  have h : qval ≤ oddStep i ∧ oddStep i ≤ Qval - 1 := by
    unfold oddStep; split <;> constructor <;> linarith
  have e := odd_step_eq pos i
  cases m with
  | init =>
    simp only [advance, liftAt, sign, width, correction, ite_true, mul_one, add_zero]
    constructor <;> linarith
  | final =>
    have hc : (Mark.final (C := C)).correction = Hval := by
      rw [correction, ite_eq_right (by norm_num [sign])]; rfl
    simp only [advance, liftAt, sign, width, hc]
    constructor <;> linarith
  | row j hj hm =>
    let R : C.RowMark := ⟨j, hj, hm⟩
    change 331 ≤ R.raw _ _ + (if R.markSign = 1 then 0 else W R.row) ∧
      R.raw _ _ + (if R.markSign = 1 then 0 else W R.row) ≤ W R.row - 331
    rcases R.raw_margin pos i with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [ite_eq_left a]; constructor <;> linarith
    · rw [ite_eq_right (by linarith : R.markSign ≠ 1)]; constructor <;> linarith

theorem advance_mod (s t : ℝ) : ModW m.width (m.advance s t) (m.liftAt t - m.liftAt s) := by
  rcases m.sign_cases with h | h
  · exact ⟨wrapBit s t, by rw [advance, correction, ite_eq_left h, h]; ring⟩
  · exact ⟨1 - wrapBit s t, by
      rw [advance, correction, ite_eq_right (by linarith : m.sign ≠ 1), h, Int.cast_sub, Int.cast_one]
      ring⟩

theorem sum_advance (pos : Bool) :
    (∑ i, m.advance (oddCycle pos i) (oddCycle pos (cycNext i))) =
      ((M : ℝ) - m.sign) / 2 * m.width := by
  unfold advance
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_next_sub (fun i => m.liftAt (oddCycle pos i)), ← Finset.sum_mul, ← Finset.sum_mul,
    sum_wrap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases m.sign_cases with h | h <;> norm_num [correction, h, M]
  ring

private theorem final_error (ht : Mesh t) :
    ∃ e : ℝ, |e - 0| ≤ 40 ∧ ModW Hval (C.height C.n t - e) (-t) := by
  have tr := C.track (i := C.n) le_rfl ht
  have hb := C.main_budget ht.1
  have he := C.accurate_end ht.1 (by simpa [Prefix, n] using tr.path)
    tr.control hb.1 hb.2
  rcases (accurate_iff ht.1).mp he with h | h
  · refine ⟨C.height C.n t - -t, by rw [sub_zero]; linarith, ?_⟩
    exact ⟨0, by simp⟩
  · refine ⟨C.height C.n t - (sgn t * Hval - t), by rw [sub_zero]; linarith, ?_⟩
    rcases ht.1.cases with h | h
    · exact ⟨1, by rw [sgn, ite_eq_left (by linarith : 0<t), Int.cast_one]; ring⟩
    · exact ⟨-1, by rw [sgn, ite_eq_right (by linarith : ¬0<t), ite_eq_left (by linarith : t<0),
        Int.cast_neg, Int.cast_one]; ring⟩

/-- Subtract a common translation and a vertex error of size at most 40.
The translation is u before the row and zero afterwards. -/
theorem vertex_errors (post : Bool) :
    ∃ c : ℝ, ∀ t, Mesh t → ∃ e : ℝ, |e - c| ≤ 40 ∧
      ModW m.width (m.actual post t - e) (m.liftAt t) := by
  cases m with
  | init =>
    refine ⟨0, fun t ht => ⟨0, by norm_num, ?_⟩⟩
    cases post <;> change ModW Hval (C.height 0 t - 0) (C.w + t) <;>
      rw [C.height_start ht, sub_zero] <;> exact ModW.refl _
  | final =>
    cases post <;> exact ⟨0, fun _ ht => final_error ht⟩
  | row i hi hm =>
    let R : C.RowMark := ⟨i, hi, hm⟩
    cases post
    · exact ⟨R.row.u, fun t _ => R.input_error t⟩
    · exact ⟨0, fun t _ => R.output_error t⟩

/-- (13) at either vertex adjoining a row, and also at both vertex marks. -/
theorem descent_count (post pos : Bool) :
    descents (m.actual post) pos = ((M : ℝ) - m.sign) / 2 + J m.width (m.actual post) pos := by
  obtain ⟨c, h⟩ := m.vertex_errors post
  have err (i : OddIdx) := h _ (odd_mesh pos i)
  choose E hE hmod using err
  let X (i : OddIdx) := m.actual post (oddCycle pos i)
  have hw : 0 < m.width := by linarith [m.width_ge]
  have edge (i : OddIdx) :
      X (cycNext i) - X i =
        m.advance (oddCycle pos i) (oddCycle pos (cycNext i)) + (E (cycNext i) - E i) +
        (longDelta m.width (X i) (X (cycNext i)) - above (X i) (X (cycNext i))) * m.width := by
    apply edge_count hw
    · have a := abs_le.mp (hE i)
      have b := abs_le.mp (hE (cycNext i))
      constructor <;> linarith [m.advance_margin pos i]
    · exact (strip_distance (C.track (m.vertex_le post) (odd_mesh pos (cycNext i))).path.2
        (C.track (m.vertex_le post) (odd_mesh pos i)).path.2).trans (by linarith [m.width_ge])
    · obtain ⟨j, hj⟩ := ((hmod (cycNext i)).sub (hmod i)).trans
        (m.advance_mod (oddCycle pos i) (oddCycle pos (cycNext i))).symm
      exact ⟨j, by unfold X; rw [← hj]; ring⟩
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => edge i)
  rw [sum_next_sub, Finset.sum_add_distrib, Finset.sum_add_distrib, m.sum_advance,
    sum_next_sub, ← Finset.sum_mul, Finset.sum_sub_distrib] at sum
  change 0 = _ + 0 + (J m.width (m.actual post) pos - descents (m.actual post) pos) * m.width at sum
  apply mul_right_cancel₀ hw.ne'
  linarith

theorem init_J (C : TwoRefContext) (pos : Bool) : J Hval (C.height 0) pos = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply short_delta
  rw [C.height_start (odd_mesh pos i), C.height_start (odd_mesh pos (cycNext i)),
    add_sub_add_left_eq_sub]
  exact (odd_mesh pos i).1.dist (odd_mesh pos (cycNext i)).1
end Mark

def fixedBit (C : TwoRefContext) (t : ℝ) (i : ℕ) : Bool :=
  if hi : i < C.n then C.rule i hi (C.height i t) else false

theorem fixed_moves (C : TwoRefContext) (t : ℝ) (lo stop : ℕ) :
    C.Moves lo stop (fun j => C.height j t) (C.fixedBit t) := by
  intro j _ _ hj
  rw [fixedBit, dite_eq_left hj]
  exact C.height_step hj t

theorem odd_rho (pos : Bool) (i : OddIdx) :
    qval ≤ rho (oddCycle pos i - oddCycle pos (cycNext i)) := by
  by_cases h : i = 0
  · subst i
    obtain ⟨a, b, c, d⟩ := odd_exception
    unfold posCycle at a b
    unfold negCycle at c d
    cases pos <;> rw [rho_eq_abs (by norm_num [a, b, c, d, Qval])] <;> norm_num [a, b, c, d, Qval, qval]
  rw [(odd_across pos h).spec.2.2]
  linarith

namespace BlockContext
variable (B : C.BlockContext)

abbrev ent := C.height B.entVertex
abbrev exitHeight := C.height B.exitVertex
def Jent := J B.entMark.width B.ent
def Jexit := J B.exitMark.width B.exitHeight

theorem ent_descents (pos : Bool) : descents B.ent pos = ((M : ℝ) - 1) / 2 + B.Jent pos := by
  have h := B.entMark.descent_count true pos
  rw [B.ent_pos] at h
  exact h

theorem exit_descents (pos : Bool) : descents B.exitHeight pos = ((M : ℝ) - (-1)) / 2 + B.Jexit pos := by
  have h := B.exitMark.descent_count false pos
  rw [B.exit_neg] at h
  exact h

theorem conserved (pos : Bool) : descents B.ent pos = descents B.exitHeight pos := by
  let count (i : OddIdx) := C.K (C.fixedBit (oddCycle pos i)) B.entVertex B.exitVertex
  have edge (i : OddIdx) :
      above (B.exitHeight (oddCycle pos i)) (B.exitHeight (oddCycle pos (cycNext i))) -
      above (B.ent (oddCycle pos i)) (B.ent (oddCycle pos (cycNext i))) =
        count i - count (cycNext i) := by
    apply C.count_forward B.ordered B.exit_le B.unmarked (C.fixed_moves _ _ _) (C.fixed_moves _ _ _)
    · intro j _ hu
      have hj : j < C.n := hu.trans_le B.exit_le
      exact ⟨C.rule j hj, (C.rule_spec hj).mono, by rw [fixedBit, dite_eq_left hj],
        by rw [fixedBit, dite_eq_left hj]⟩
    · intro j _ hu
      have h := C.fixed_main (hu.trans B.exit_le) (odd_mesh pos i) (odd_mesh pos (cycNext i))
      constructor <;> linarith [odd_rho pos i]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => edge i)
  have hz := sum_next_sub count
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hz
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hz, sub_self, sub_eq_zero] at h
  exact h.symm

theorem J_change (pos : Bool) : B.Jent pos - B.Jexit pos = 1 := by
  linarith [B.conserved pos, B.ent_descents pos, B.exit_descents pos]
end BlockContext

/-! ### Long edges at the entrance -/

def Outer (C : TwoRefContext) (t y : ℝ) := Hval - C.f < |t + y|
def EndsOuter (C : TwoRefContext) (t : ℝ) := C.Outer t (C.height C.n t)

theorem tracked_alt (ht : Mesh t) :
    |t + C.height C.n t| < C.r ∨ C.EndsOuter t :=
  C.endpoint_alternative (by simpa [Prefix, n] using (C.track (i := C.n) le_rfl ht).path)

namespace RowMark
variable (R : C.RowMark)

abbrev bit (t : ℝ) := C.rule R.idx R.hi (R.input t)

theorem step (t : ℝ) : R.output t = R.input t + R.row.step (R.bit t) := C.height_step R.hi t
theorem mem (ht : Mesh t) : InStrip (R.input t) := (R.controlled ht).path.2

theorem can (ht : Mesh t) : C.Can C.U_main R.idx R.hi t (R.input t) (R.bit t) := by
  have h := (C.rule_spec R.hi).valid (indexOf t)
  rw [index_val ht] at h
  exact h

theorem cap_le (C : TwoRefContext) (t : ℝ) : C.kappa C.U_main t ≤ C.U_main := min_le_right _ _

theorem high_up (hs : Mesh s)
    (h : W R.row < R.input t - R.input s) (hb : R.bit t = true) :
    ∃ y, Mesh y ∧ R.input t ≤ R.input y ∧ R.input y < R.row.u - Hval + C.kappa C.U_main y ∧
      R.input t - R.input s - R.row.size < C.kappa C.U_main y - R.row.v := by
  have lo := (R.mem hs).bounds.1
  have hw := (width_bounds R.row).1
  have hp : 0 < R.input t := by unfold W at h; linarith [R.k_nonneg]
  obtain ⟨j, hj, hf⟩ := C.forced_up (C.rule_spec R.hi) hp hb
  let y := j.valR
  have ey : indexOf y = j := MeshIdx.injective (index_val j.mesh)
  have he : C.fixedY R.idx j = R.input y := by rw [input, height, ey]
  rw [he] at hj
  change ¬ C.Can C.U_main R.idx R.hi y (C.fixedY R.idx j) false at hf
  rw [he] at hf
  have legal : R.row.Legal (R.input y) false := by
    rw [Row.legal_down (R.mem j.mesh)]
    unfold Row.size at hw
    linarith [R.row.hv]
  obtain ⟨hr, hr', hg⟩ := C.violation R.hi C.main_valid (R.controlled j.mesh) legal hf
  change R.input y < C.own y R.idx at hr'
  have hrl := C.ref_legal y R.hi
  rw [hr, Bool.not_false, Row.legal_up ((C.own y).mem _ R.hi.le)] at hrl
  rw [gap, abs_of_neg (sub_neg.mpr hr')] at hg
  change Nval - C.kappa C.U_main y < -(R.input y - C.own y R.idx) + R.row.size at hg
  change C.own y R.idx ≤ Hval - R.row.v at hrl
  refine ⟨y, j.mesh, hj, ?_⟩
  unfold Row.size at hg ⊢
  constructor <;> linarith

theorem low_down (ht : Mesh t)
    (h : W R.row < R.input t - R.input s) (hb : R.bit s = false) :
    ∃ y, Mesh y ∧ R.input y ≤ R.input s ∧ Hval - R.row.v - C.kappa C.U_main y < R.input y ∧
      R.input t - R.input s - R.row.size < C.kappa C.U_main y - R.row.u := by
  have hi := (R.mem ht).bounds.2
  have hw := (width_bounds R.row).1
  have hp : R.input s < 0 := by unfold W at h; linarith [R.k_nonneg]
  obtain ⟨j, hj, hf⟩ := C.forced_down (C.rule_spec R.hi) hp hb
  let y := j.valR
  have ey : indexOf y = j := MeshIdx.injective (index_val j.mesh)
  have he : C.fixedY R.idx j = R.input y := by rw [input, height, ey]
  rw [he] at hj
  change ¬ C.Can C.U_main R.idx R.hi y (C.fixedY R.idx j) true at hf
  rw [he] at hf
  have legal : R.row.Legal (R.input y) true := by
    rw [Row.legal_up (R.mem j.mesh)]
    unfold Row.size at hw
    linarith [R.row.hu]
  obtain ⟨hr, hr', hg⟩ := C.violation R.hi C.main_valid (R.controlled j.mesh) legal hf
  change C.own y R.idx < R.input y at hr'
  have hrl := C.ref_legal y R.hi
  rw [hr, Bool.not_true, Row.legal_down ((C.own y).mem _ R.hi.le)] at hrl
  rw [gap, abs_of_pos (sub_pos.mpr hr')] at hg
  change Nval - C.kappa C.U_main y < R.input y - C.own y R.idx + R.row.size at hg
  change R.row.u - Hval ≤ C.own y R.idx at hrl
  refine ⟨y, j.mesh, hj, ?_⟩
  unfold Row.size at hg ⊢
  constructor <;> linarith

/-- Differing steps cannot leave a long edge. The last inequality is (14). -/
theorem retained (ht : Mesh t) (hs : Mesh s) (h : W R.row < R.output t - R.output s) :
    W R.row < R.input t - R.input s ∧ R.bit t = R.bit s ∧
    R.input t - R.input s - R.row.size < C.U_main := by
  rw [R.step, R.step] at h
  have hd := (width_bounds R.row).1
  have hn := (width_bounds R.row).2.1
  have hv := strip_distance (R.mem ht) (R.mem hs)
  have eq : R.bit t = R.bit s := by
    by_contra he
    cases ht' : R.bit t <;> cases hs' : R.bit s <;> rw [ht', hs'] at h he <;>
      try contradiction
    · rw [Row.step_down, Row.step_up] at h
      unfold Row.size at hn
      linarith [le_abs_self (R.input t - R.input s)]
    · have le : R.input t ≤ R.input s := by
        by_contra! hl
        have hb : R.bit s = true := (C.rule_spec R.hi).mono hl.le ht'
        rw [hs'] at hb; contradiction
      rw [Row.step_down, Row.step_up] at h
      unfold Row.size at hd
      linarith
  rw [eq, add_sub_add_right_eq_sub] at h
  refine ⟨h, eq, ?_⟩
  cases hb : R.bit s
  · obtain ⟨y, _, _, _, hu⟩ := R.low_down ht h hb
    linarith [R.row.hu, cap_le C y]
  · obtain ⟨y, _, _, _, hu⟩ := R.high_up hs h (eq.trans hb)
    linarith [R.row.hv, cap_le C y]

theorem legal_inward (ht : Mesh t) (hs : Mesh s) {b : Bool}
    (h : R.row.size < |R.input s - R.input t|) (hin : Inward (R.input t) (R.input s) b) :
    R.row.Legal (R.input t) b := by
  have hs' := (R.mem hs).bounds
  unfold Row.size at h
  cases b
  · change R.input s ≤ R.input t at hin
    rw [abs_of_nonpos (sub_nonpos.mpr hin)] at h
    exact (Row.legal_down (R.mem ht)).mpr (by linarith [R.row.hv])
  · change R.input t ≤ R.input s at hin
    rw [abs_of_nonneg (sub_nonneg.mpr hin)] at h
    exact (Row.legal_up (R.mem ht)).mpr (by linarith [R.row.hu])

theorem can_inward (ht : Mesh t) (hs : Mesh s) {b : Bool}
    (h : C.kappa C.U_main t < |R.input s - R.input t| - R.row.size) (hin : Inward (R.input t) (R.input s) b) :
    C.Can C.U_main R.idx R.hi t (R.input t) b := by
  have hl := R.legal_inward ht hs (by linarith [(C.kappa_bounds ht.1 C.main_valid).1]) hin
  by_contra hn
  obtain ⟨_, hr, hg⟩ := C.violation R.hi C.main_valid (R.controlled ht) hl hn
  have hw := ((C.own t).mem _ R.hi.le).bounds
  have hw' := (R.mem hs).bounds
  change Nval - C.kappa C.U_main t < |R.input t - C.own t R.idx| + R.row.size at hg
  cases b
  · change R.input t < C.own t R.idx at hr
    change R.input s ≤ R.input t at hin
    rw [abs_of_neg (sub_neg.mpr hr)] at hg
    rw [abs_of_nonpos (sub_nonpos.mpr hin)] at h
    linarith
  · change C.own t R.idx < R.input t at hr
    change R.input t ≤ R.input s at hin
    rw [abs_of_pos (sub_pos.mpr hr)] at hg
    rw [abs_of_nonneg (sub_nonneg.mpr hin)] at h
    linarith

private theorem improve_inward (ht : Mesh t) (hs : Mesh s) (ho : t * s ≤ 0)
    (hm : |t| ≤ (Qval + 1) / 2)
    (h : Qval - 1 - 9 < |R.input s - R.input t| - R.row.size) :
    rho (t - s) - 4 < |R.input s - R.input t| - R.row.size := by
  have hk : C.kappa C.U_main t < |R.input s - R.input t| - R.row.size := by
    have he : C.kappa C.U_main t ≤ |t| + 2 := (C.kappa_bounds ht.1 C.main_valid).2.2
    linarith
  obtain ⟨b, hb⟩ : ∃ b, Inward (R.input t) (R.input s) b := by
    rcases le_total (R.input t) (R.input s) with e | e
    · exact ⟨true, e⟩
    · exact ⟨false, e⟩
  have he := C.inward_bridge R.hi C.main_valid (R.controlled hs).path (R.controlled ht)
    (C.inner_budget (by linarith : |t| ≤ Qval - 10)) hb (R.can_inward ht hs hk hb)
    (ht.1.dist hs.1) (opposite_direction ho)
  change rho (t - s) - (2 + 2) < |(|R.input s - R.input t| - R.row.size)| at he
  rw [abs_of_pos (by linarith)] at he
  linarith

theorem output_short (hs : Mesh s) (ht : Mesh t) (ha : Across s t) :
    |R.output s - R.output t| ≤ W R.row := by
  obtain ⟨ho, hm, hr⟩ := ha.spec
  have h := C.opposite_bridge R.hi C.main_valid (R.controlled ht) (R.controlled hs)
    (C.main_budget hs.1) (C.main_budget ht.1) ho.le
  rw [abs_sub_comm (R.input t)] at h
  change rho (s - t) - (7 + 2) < |(|R.input s - R.input t| - R.row.size)| at h
  by_contra! hn
  have e : W R.row < |R.input s - R.input t| ∧
      |R.input s - R.input t| - R.row.size < C.U_main := by
    rcases lt_abs.mp hn with hn | hn
    · obtain ⟨a, _, b⟩ := R.retained hs ht hn
      rw [abs_of_pos (R.width_pos.trans a)]; exact ⟨a, b⟩
    · obtain ⟨a, _, b⟩ := R.retained ht hs (by linarith)
      rw [abs_sub_comm, abs_of_pos (R.width_pos.trans a)]; exact ⟨a, b⟩
  rw [abs_of_pos (by linarith [(width_bounds R.row).1])] at h
  have hc : C.U_main ≤ Qval - 5 := min_le_left _ _
  rcases le_total |s| |t| with l | l
  · have h' := R.improve_inward hs ht ho.le (by rcases hm with hm | hm <;> linarith)
      (by rw [abs_sub_comm]; linarith)
    rw [abs_sub_comm] at h'
    linarith
  · have h' := R.improve_inward ht hs (by rw [mul_comm]; exact ho.le)
      (by rcases hm with hm | hm <;> linarith) (by linarith)
    rw [rho_sub_comm] at h'
    linarith

private theorem force_far (ht : Mesh t) (hs : Mesh s) (ht' : |t| = 2)
    (hk : qval - 9 < C.kappa C.U_main s) : 8 ≤ |R.input t - R.input s| := by
  have hm := (C.kappa_bounds hs.1 C.main_valid).2.2
  have hj : rho (t - s) - 9 < |R.input t - R.input s| := (C.fixed_main R.hi.le ht hs).1
  rw [rho_eq_abs (by linarith [abs_sub t s, hs.1.2])] at hj
  have hb := abs_sub_abs_le_abs_sub s t
  rw [abs_sub_comm] at hb
  linarith

private theorem large_inward (ht : Mesh t) (hs : Mesh s) (hm : |s| ≤ |t|)
    (hd : |t - s| = qval) (hb : Inward (R.input t) (R.input s) (R.bit t))
    (hl : R.row.size < |R.input s - R.input t|) :
    qval - 9 < |R.input s - R.input t| - R.row.size := by
  have h := C.larger_inward_bridge R.hi C.main_valid (R.controlled hs) (R.controlled ht)
    (C.main_budget ht.1) hb (R.can ht) hm
  change rho (t - s) - (7 + 2) < |(|R.input s - R.input t| - R.row.size)| at h
  rw [abs_of_pos (sub_pos.mpr hl), rho_eq_abs (by linarith), hd] at h
  linarith

theorem inward_outer (ht : Mesh t) (hs : Mesh s) (hd : |t - s| = qval)
    (hb : Inward (R.input t) (R.input s) (R.bit t))
    (hl : R.row.size < |R.input s - R.input t|)
    (hu : |R.input s - R.input t| - R.row.size < C.U_main) : C.EndsOuter t := by
  rcases tracked_alt (C := C) ht with hc | ho
  · have hsuf : C.Suffix (R.idx + 1) (R.input t + R.row.step (R.bit t)) (C.height C.n t) := by
      rw [← R.step]; exact C.fixed_suffix R.hi ht
    have h := C.central_bridge_q R.hi (R.controlled hs).path hb hsuf hc hd
    change qval - 2 * C.r < |(|R.input s - R.input t| - R.row.size)| at h
    rw [abs_of_pos (sub_pos.mpr hl)] at h
    linarith [show C.U_main ≤ qval - 2 * C.r from min_le_right _ _]
  · exact ho

/-- In a surviving exception the small endpoint moves inward. In
particular this uses a forcing witness only at a strictly nonzero height. -/
theorem long_exception (ht : Mesh t) (hs : Mesh s)
    (hm : (|t| = 2 ∧ |s| = Qval - 2) ∨ (|t| = Qval - 2 ∧ |s| = 2))
    (hd : |t - s| = qval) (h : W R.row < R.output t - R.output s) :
    (R.bit t = true ∧ R.bit s = true ∧ 0 < R.input t ∧ |t| = Qval - 2 ∧ C.EndsOuter s) ∨
    (R.bit t = false ∧ R.bit s = false ∧ R.input s < 0 ∧ |s| = Qval - 2 ∧ C.EndsOuter t) := by
  obtain ⟨hl, he, hu⟩ := R.retained ht hs h
  have h₀ := (width_bounds R.row).1.trans_lt hl
  have e := R.width_pos.trans hl
  have e' : R.input s < R.input t := by linarith
  have h₁ := (R.mem ht).bounds.2
  have h₂ := (R.mem hs).bounds.1
  have hc : C.U_main ≤ Qval - 5 := min_le_left _ _
  have hs' : R.input s < 0 := by unfold W at hl; linarith [R.k_nonneg]
  have ht' : 0 < R.input t := by unfold W at hl; linarith [R.k_nonneg]
  cases hb : R.bit s
  · right
    have ha := he.trans hb
    rcases hm with hm | hm
    · refine ⟨ha, rfl, hs', hm.2, R.inward_outer ht hs hd (by rw [ha]; exact e'.le) ?_ ?_⟩ <;>
        rw [abs_sub_comm, abs_of_pos e] <;> assumption
    · have hq := R.large_inward ht hs (by linarith) hd (by rw [ha]; exact e'.le)
        (by rw [abs_sub_comm, abs_of_pos e]; exact h₀)
      rw [abs_sub_comm, abs_of_pos e] at hq
      obtain ⟨y, hy, hy', hy₁, hy₂⟩ := R.low_down ht hl hb
      have hd' := R.force_far hs hy hm.2 (by linarith [R.row.hu])
      rw [abs_of_nonneg (sub_nonneg.mpr hy')] at hd'
      unfold Row.size at hq
      linarith [R.row.hu, cap_le C y]
  · left
    have ha := he.trans hb
    have hds : |s - t| = qval := (abs_sub_comm _ _).trans hd
    rcases hm with hm | hm
    · have hq := R.large_inward hs ht (by linarith) hds (by rw [hb]; exact e'.le)
        (by rw [abs_of_pos e]; exact h₀)
      rw [abs_of_pos e] at hq
      obtain ⟨y, hy, hy', hy₁, hy₂⟩ := R.high_up hs hl ha
      have hd' := R.force_far ht hy hm.1 (by linarith [R.row.hv])
      rw [abs_of_nonpos (sub_nonpos.mpr hy')] at hd'
      unfold Row.size at hq
      linarith [R.row.hv, cap_le C y]
    · refine ⟨ha, rfl, ht', hm.1, R.inward_outer hs ht hds (by rw [hb]; exact e'.le) ?_ ?_⟩ <;>
        rw [abs_of_pos e] <;> assumption
end RowMark

/-- The small and large endpoint in each of the two cycles. -/
def small (pos : Bool) : ℝ := if pos then 2 else -2
def large (pos : Bool) : ℝ := if pos then Qval - 2 else -Qval + 2

theorem small_mesh (pos : Bool) : Mesh (small pos) := by
  cases pos
  · change Mesh (-2)
    exact odd_exception.2.2.2 ▸ (show Mesh (negCycle (cycNext 0)) from odd_mesh false _)
  · exact Half.left.mesh

theorem large_mesh (pos : Bool) : Mesh (large pos) := by
  cases pos
  · change Mesh (-Qval + 2)
    exact odd_exception.2.2.1 ▸ (show Mesh (negCycle 0) from odd_mesh false _)
  · exact Half.right.mesh

theorem exc_dist (pos : Bool) : |small pos - large pos| = qval := by
  cases pos <;> norm_num [small, large, Qval, qval]

theorem exc_rho (pos : Bool) : rho (small pos - large pos) = qval := by
  rw [rho_eq_abs (by rw [exc_dist]; norm_num [Qval, qval]), exc_dist]

theorem exc_J {X : ℝ → ℝ} {w : ℝ} (pos : Bool)
    (h : ∀ s t, Mesh s → Mesh t → Across s t → |X s - X t| ≤ w) :
    J w X pos = if pos then longDelta w (X (small pos)) (X (large pos))
      else longDelta w (X (large pos)) (X (small pos)) := by
  rw [J_exception _ _ _ h]
  obtain ⟨a, b, c, d⟩ := odd_exception
  unfold posCycle at a b
  unfold negCycle at c d
  cases pos <;> simp [a, b, c, d, small, large]

namespace BlockContext
variable (B : C.BlockContext)

theorem ent_short (s t : ℝ) (hs : Mesh s) (ht : Mesh t) (ha : Across s t) :
    |B.ent s - B.ent t| ≤ B.entMark.width := by
  unfold ent entVertex
  rcases B.entrance with h | ⟨i, hi, hm, h⟩
  · rw [h]
    change |C.height 0 s - C.height 0 t| ≤ Hval
    rw [C.height_start hs, C.height_start ht, add_sub_add_left_eq_sub]
    exact hs.1.dist ht.1
  · rw [h]
    exact (RowMark.mk (C := C) i hi hm).output_short hs ht ha

theorem Jent_le (pos : Bool) : B.Jent pos ≤ 1 := by
  rw [Jent, J_exception _ _ _ B.ent_short]
  unfold longDelta
  split_ifs <;> norm_num

theorem ent_inc (pos : Bool) (h : B.Jent pos = 1) :
    C.EndsOuter (small pos) ∧ ∃ R : C.RowMark, B.entMark = .row R.idx R.hi R.marked ∧
      R.bit (large pos) = pos ∧ (if pos then 0 < R.input (large pos) else R.input (large pos) < 0) := by
  rcases B.entrance with e | ⟨i, hi, hm, e⟩
  · unfold Jent ent entVertex at h
    rw [e] at h
    change J Hval (C.height 0) pos = 1 at h
    rw [Mark.init_J] at h; norm_num at h
  let R : C.RowMark := ⟨i, hi, hm⟩
  rw [Jent, exc_J _ B.ent_short] at h
  unfold ent entVertex at h
  rw [e] at h
  cases pos
  · change longDelta (W R.row) (R.output (large false)) (R.output (small false)) = 1 at h
    have he : W R.row < R.output (small false) - R.output (large false) := by
      unfold longDelta at h; split_ifs at h <;> first | assumption | norm_num at h
    rcases R.long_exception (small_mesh false) (large_mesh false)
        (by left; norm_num [small, large, Qval]) (exc_dist false) he with h' | h'
    · norm_num [small, Qval] at h'
    · exact ⟨h'.2.2.2.2, R, e, h'.2.1, h'.2.2.1⟩
  · change longDelta (W R.row) (R.output (small true)) (R.output (large true)) = 1 at h
    have he : W R.row < R.output (large true) - R.output (small true) := by
      unfold longDelta at h; split_ifs at h <;> first | assumption | norm_num at h
    rcases R.long_exception (large_mesh true) (small_mesh true)
        (by right; norm_num [small, large, Qval]) ((abs_sub_comm _ _).trans (exc_dist true)) he
        with h' | h'
    · exact ⟨h'.2.2.2.2, R, e, h'.1, h'.2.2.1⟩
    · norm_num [small, Qval] at h'

theorem not_both_increase : ¬ (B.Jent true = 1 ∧ B.Jent false = 1) := by
  rintro ⟨hp, hn⟩
  obtain ⟨_, ⟨i, hi, hm⟩, he, hb, hh⟩ := B.ent_inc true hp
  obtain ⟨_, ⟨j, hj, hj'⟩, he', hb', hh'⟩ := B.ent_inc false hn
  have e : i = j := Mark.row.inj (he.symm.trans he')
  subst j
  let R : C.RowMark := ⟨i, hi, hm⟩
  change 0 < R.input (large true) at hh
  change R.input (large false) < 0 at hh'
  have h : R.bit (large false) = true := (C.rule_spec hi).mono (hh'.trans hh).le hb
  exact Bool.noConfusion (hb'.symm.trans h)
end BlockContext

/-! ### Exit distances. Only scalar expressions are reflected. -/

/-- In these coordinates the cycle with the chosen decrease is negative. -/
def face (pos : Bool) (x : ℝ) := if pos then -x else x

theorem face_add (pos : Bool) (x y : ℝ) : face pos (x + y) = face pos x + face pos y := by
  cases pos <;> simp [face, add_comm]

theorem face_sub (pos : Bool) (x y : ℝ) : face pos (x - y) = face pos x - face pos y := by
  cases pos <;> simp [face, sub_eq_add_neg, add_comm]

theorem face_abs (pos : Bool) (x : ℝ) : |face pos x| = |x| := by cases pos <;> simp [face]

theorem face_abs_sub (pos : Bool) (x y : ℝ) :
    |face pos x - face pos y| = |x - y| := by rw [← face_sub, face_abs]

theorem face_large (pos : Bool) : face pos (large pos) = -Qval + 2 := by
  cases pos <;> norm_num [face, large, Qval]

theorem face_small (pos : Bool) : face pos (small pos) = -2 := by cases pos <;> simp [face, small]
theorem face_other (pos : Bool) : face pos (small (!pos)) = 2 := by cases pos <;> simp [face, small]

theorem face_step (pos : Bool) (a : Row) :
    face pos (a.step (!pos)) - face pos (a.step pos) = a.size := by
  cases pos <;> simp [face, Row.size]
  ring

theorem face_strip {p : ℝ} (pos : Bool) (h : InStrip p) : InStrip (face pos p) := by
  rw [InStrip, face_abs]; exact h

namespace RowMark
variable (R : C.RowMark)

theorem wide_width (hd : Hval + 23 < R.row.size) : W R.row = R.row.size := by
  unfold W k tau; rw [abs_of_pos (by linarith)]; ring

theorem d_upper : R.row.size ≤ Hval + Tval := by
  have h := R.k_le
  unfold k tau at h
  linarith [(abs_le.mp h).2]

private theorem tight_opposite (hs : Mesh s) (ht : Mesh t)
    (ho : s * t ≤ 0) (hl : |s| ≤ (Qval + 1) / 2) :
    |R.input s - R.input t| < Nval - rho (s - t) + 4 := by
  have h := C.joint_directed (b := 2) C.main_valid C.fixedHist R.hi.le (indexOf t) (indexOf s)
  rw [index_val hs, index_val ht] at h
  have h' := (h (C.inner_budget (by linarith)) (opposite_direction ho)).2
  rw [abs_sub_comm]
  exact h'.trans_le (by norm_num)

theorem exit_opposite (hd : Hval + 23 < R.row.size)
    (hs : Mesh s) (ht : Mesh t) (ho : s * t ≤ 0)
    (hm : |s| + |t| ≤ Qval + 1) (hr : Qval - 1 ≤ rho (s - t)) :
    |R.input s - R.input t| < R.row.size - rho (s - t) + 9 := by
  have h := C.opposite_bridge R.hi C.main_valid (R.controlled ht) (R.controlled hs)
    (C.main_budget hs.1) (C.main_budget ht.1) ho
  rw [abs_sub_comm (R.input t)] at h
  change rho (s - t) - (7 + 2) < |(|R.input s - R.input t| - R.row.size)| at h
  have hu : |R.input s - R.input t| < Nval - rho (s - t) + 4 := by
    rcases le_total |s| |t| with e | e
    · exact R.tight_opposite hs ht ho (by linarith)
    · rw [abs_sub_comm, rho_sub_comm]
      exact R.tight_opposite ht hs (by rw [mul_comm]; exact ho) (by linarith)
  rcases lt_abs.mp h with h | h <;> linarith

theorem exit_across (hd : Hval + 23 < R.row.size) (hs : Mesh s) (ht : Mesh t)
    (ha : Across s t) : |R.input s - R.input t| < R.row.size - rho (s - t) + 9 := by
  obtain ⟨ho, hm, hr⟩ := ha.spec
  exact R.exit_opposite hd hs ht ho.le (by rcases hm with hm | hm <;> linarith) hr.ge

theorem anti_exit (hd : Hval + 23 < R.row.size) (pos : Bool) :
    Qval - 4 < |R.input (small pos) - R.input (large (!pos))| ∧
    |R.input (small pos) - R.input (large (!pos))| < R.row.size - Qval + 9 := by
  have ho : small pos * large (!pos) ≤ 0 := by cases pos <;> norm_num [small, large, Qval]
  have hr : rho (small pos - large (!pos)) = Qval := by
    cases pos <;> rw [rho_eq_abs (by norm_num [small, large, Qval])] <;> norm_num [small, large, Qval]
  have h := C.joint_directed (b := 2) C.main_valid C.fixedHist R.hi.le (indexOf (large (!pos)))
    (indexOf (small pos))
  rw [index_val (large_mesh _), index_val (small_mesh _)] at h
  have h' := (h (C.inner_budget (by cases pos <;> norm_num [small, Qval]))
    (opposite_direction ho)).1
  rw [hr] at h'
  constructor
  · rw [abs_sub_comm]
    apply lt_of_le_of_lt _ h'
    norm_num
  · rw [← hr]
    exact R.exit_opposite hd (small_mesh _) (large_mesh _) ho
      (by cases pos <;> norm_num [small, large, Qval]) (by linarith)

/-- Signed drop along the exceptional edge, positive on a decrease. -/
def excGap (pos : Bool) :=
  face pos (R.input (large pos)) - face pos (R.input (small pos))

theorem abs_excGap (pos : Bool) :
    |R.excGap pos| = |R.input (small pos) - R.input (large pos)| := by
  rw [excGap, face_abs_sub, abs_sub_comm]

/-- (15), including both strict upper estimates. -/
theorem exit_exception (hd : Hval + 23 < R.row.size) (pos : Bool) (hl : R.row.size < |R.excGap pos|) :
    qval - 2 * tau R.row - 17 < |R.excGap pos| - R.row.size ∧
    |R.excGap pos| - R.row.size < Nval - qval + 9 - R.row.size ∧
    Nval - qval + 9 - R.row.size < qval - 6 := by
  have hp := R.projected_lower (small_mesh pos) (large_mesh pos)
  have hu : |R.input (small pos) - R.input (large pos)| <
      Nval - rho (small pos - large pos) + 9 :=
    (C.fixed_main R.hi.le (small_mesh pos) (large_mesh pos)).2
  rw [R.abs_excGap] at hl ⊢
  rw [exc_rho] at hu
  rw [exc_rho, k, abs_of_pos (by unfold tau; linarith : 0 < tau R.row)] at hp
  refine ⟨?_, by linarith, by linarith⟩
  rcases proj_cases R.row (R.mem (small_mesh pos)) (R.mem (large_mesh pos)) with ⟨_, e⟩ | e
  · rw [R.wide_width hd] at e; linarith
  · unfold x at hp
    rw [e, abs_of_pos (sub_pos.mpr hl)] at hp
    linarith

theorem small_outer (hd : Hval + 23 < R.row.size) {pos b : Bool} {y : ℝ}
    (hl : R.row.size < |R.excGap pos|)
    (hin : Inward (R.input (small pos)) (R.input (large pos)) b)
    (hy : C.Suffix (R.idx + 1) (R.input (small pos) + R.row.step b) y) :
    C.Outer (small pos) y := by
  have hp := C.prefix_step R.hi (R.controlled (small_mesh pos)).path
    (show R.row.Legal (R.input (small pos)) b from hy.start)
  rcases C.endpoint_alternative (by simpa using hp.append hy :
      Strip C.body (C.w + small pos) y) with hc | ho
  · have h := C.central_bridge R.hi (R.controlled (large_mesh pos)).path hin hy hc
      ((small_mesh pos).1.dist (large_mesh pos).1)
    change rho (small pos - large pos) - 4 <
      |(|R.input (large pos) - R.input (small pos)| - R.row.size)| at h
    rw [exc_rho, abs_sub_comm (R.input (large pos)), ← R.abs_excGap,
      abs_of_pos (sub_pos.mpr hl)] at h
    linarith [(R.exit_exception hd pos hl).2]
  · exact ho

theorem large_in (pos : Bool) (hl : R.row.size < R.excGap pos) :
    Inward (R.input (large pos)) (R.input (small pos)) pos := by
  have hn := R.row.size_nonneg
  cases pos <;> simp only [excGap, face, Inward, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;>
    linarith

theorem small_in (pos : Bool) (hl : R.row.size < R.excGap pos) :
    Inward (R.input (small pos)) (R.input (large pos)) (!pos) := by
  cases pos <;> exact R.large_in _ hl

theorem large_legal (pos : Bool) (hl : R.row.size < R.excGap pos) :
    R.row.Legal (R.input (large pos)) pos := by
  apply R.legal_inward (large_mesh pos) (small_mesh pos) _ (R.large_in pos hl)
  rw [← R.abs_excGap]
  exact hl.trans_le (le_abs_self _)

theorem small_legal (pos : Bool) (hl : R.row.size < R.excGap pos) :
    R.row.Legal (R.input (small pos)) (!pos) := by
  apply R.legal_inward (small_mesh pos) (large_mesh pos) _ (R.small_in pos hl)
  rw [abs_sub_comm, ← R.abs_excGap]
  exact hl.trans_le (le_abs_self _)
end RowMark

namespace BlockContext
variable (B : C.BlockContext) {R : C.RowMark}

theorem Jexit_formula (he : B.exitMark = .row R.idx R.hi R.marked)
    (hd : Hval + 23 < R.row.size) (pos : Bool) :
    B.Jexit pos = if R.row.size < -R.excGap pos then 1
      else if R.row.size < R.excGap pos then -1 else 0 := by
  unfold Jexit exitHeight exitVertex
  rw [he]
  change J (W R.row) R.input pos = _
  rw [R.wide_width hd, exc_J]
  · cases pos <;> simp only [longDelta, RowMark.excGap, face, Bool.false_eq_true,
      ite_true, ite_false, neg_sub_neg, neg_sub]
  · intro s t hs ht ha
    have h := R.exit_across hd hs ht ha
    rw [ha.spec.2.2] at h
    linarith

/-- Each cycle spends exactly one unit, either at the entrance or at the exit. -/
theorem alternative (he : B.exitMark = .row R.idx R.hi R.marked)
    (hd : Hval + 23 < R.row.size) (pos : Bool) :
    (R.row.size < R.excGap pos ∧ B.Jexit pos = -1 ∧ B.Jent pos = 0) ∨
    (|R.excGap pos| ≤ R.row.size ∧ B.Jexit pos = 0 ∧ B.Jent pos = 1) := by
  have hj := B.Jexit_formula he hd pos
  have hc := B.J_change pos
  have hu := B.Jent_le pos
  split_ifs at hj
  · exfalso; linarith
  · left; exact ⟨by assumption, hj, by linarith⟩
  · right; exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hj, by linarith⟩

theorem exit_decrease (he : B.exitMark = .row R.idx R.hi R.marked)
    (hd : Hval + 23 < R.row.size) : ∃ pos, R.row.size < R.excGap pos ∧ B.Jexit pos = -1 := by
  rcases B.alternative he hd true with h | h
  · exact ⟨true, h.1, h.2.1⟩
  rcases B.alternative he hd false with h' | h'
  · exact ⟨false, h'.1, h'.2.1⟩
  exact (B.not_both_increase ⟨h.2.2, h'.2.2⟩).elim
end BlockContext

/-! ### The extra path through the exit -/

variable {i : ℕ} {p q y : ℝ}

theorem continue_strip (C : TwoRefContext) (hi : i ≤ C.n) (hp : InStrip p) :
    ∃ y, C.Suffix i p y := by
  induction hi using Nat.decreasingInduction generalizing p with
  | self =>
    exact ⟨p, by unfold Suffix n; rw [List.drop_length]; exact Run.nil hp⟩
  | of_succ i hi ih =>
    have h := Row.greedy (C.size_bounds i hi).2 hp
    obtain ⟨b, hb⟩ : ∃ b, C.body[i].Legal p b := by
      rcases le_total p C.body[i].mid with e | e
      · exact ⟨true, h.1 e⟩
      · exact ⟨false, h.2 e⟩
    obtain ⟨y, hy⟩ := ih hb
    refine ⟨y, ?_⟩
    unfold Suffix
    rw [List.drop_eq_getElem_cons hi]
    exact Run.cons hp b hy

namespace RowMark
variable (R : C.RowMark)

theorem other_gap (pos : Bool) :
    face pos (R.input (small (!pos))) - face pos (R.input (large (!pos))) = R.excGap (!pos) := by
  cases pos <;> simp only [face, excGap, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_true, ite_false, neg_sub_neg]

/-- The tracked small point of the other cycle is on the inward side
of the large point, when the other exception is short. -/
theorem order_other (hd : Hval + 23 < R.row.size) (pos : Bool)
    (hl : R.row.size < R.excGap pos) (ho : |R.excGap (!pos)| ≤ R.row.size) :
    0 < face pos (R.input (large pos)) - face pos (R.input (small (!pos))) ∧
    face pos (R.input (large pos)) - face pos (R.input (small (!pos))) < R.row.size - Qval + 9 := by
  have a := R.anti_exit hd (!pos)
  rw [Bool.not_not, abs_sub_comm, ← face_abs_sub pos] at a
  have b := (R.anti_exit hd pos).2
  rw [← face_abs_sub pos, abs_lt] at b
  have e := (R.exit_exception hd pos (hl.trans_le (le_abs_self _))).1
  rw [abs_of_pos (R.row.size_nonneg.trans_lt hl), excGap, tau] at e
  have c := (R.other_gap pos).trans_le ((le_abs_self _).trans ho)
  rcases lt_abs.mp a.1 with h | h
  · exact ⟨by linarith, (abs_lt.mp a.2).2⟩
  · exfalso
    linarith [R.d_upper]

/-- (16) when both exceptions decrease. -/
theorem extra_both (hd : Hval + 23 < R.row.size) (pos : Bool)
    (ho : R.row.size < R.excGap (!pos)) :
    ∃ s y, C.Suffix (R.idx + 1) s y ∧ C.Outer (small (!pos)) y ∧
      |R.input (large pos) + R.row.step pos - s| ≤ R.row.size := by
  have hleg := R.small_legal (!pos) ho
  obtain ⟨y, hy⟩ := C.continue_strip R.hi hleg
  refine ⟨_, y, hy, R.small_outer hd (ho.trans_le (le_abs_self _)) (R.small_in (!pos) ho) hy, ?_⟩
  have h := (R.anti_exit hd (!pos)).2
  rw [Bool.not_not, abs_sub_comm] at h
  rw [Bool.not_not, add_sub_add_right_eq_sub]
  linarith

/-- (16) using the original tracked suffix of the other small label. -/
theorem extra_tracked (hd : Hval + 23 < R.row.size) (pos : Bool) (hl : R.row.size < R.excGap pos)
    (ho : |R.excGap (!pos)| ≤ R.row.size) (hout : C.EndsOuter (small (!pos))) :
    ∃ s y, C.Suffix (R.idx + 1) s y ∧ C.Outer (small (!pos)) y ∧
      |R.input (large pos) + R.row.step pos - s| ≤ R.row.size := by
  refine ⟨R.output (small (!pos)), _, C.fixed_suffix R.hi (small_mesh _), hout, ?_⟩
  have h := R.order_other hd pos hl ho
  rw [R.step, ← face_abs_sub pos, face_add, face_add, abs_le]
  rcases (show R.bit (small (!pos)) = pos ∨ R.bit (small (!pos)) = (!pos) by
    cases pos <;> cases R.bit (small (!_)) <;> simp) with he | he <;>
    rw [he] <;> constructor <;> linarith [face_step pos R.row]
end RowMark

theorem BlockContext.extra_strip (B : C.BlockContext) {R : C.RowMark}
    (he : B.exitMark = .row R.idx R.hi R.marked) (hd : Hval + 23 < R.row.size)
    (pos : Bool) (hl : R.row.size < R.excGap pos) :
    ∃ s y, C.Suffix (R.idx + 1) s y ∧ C.Outer (small (!pos)) y ∧
      |R.input (large pos) + R.row.step pos - s| ≤ R.row.size ∧ R.row.size < Nval - Qval := by
  suffices h : ∃ s y, C.Suffix (R.idx + 1) s y ∧ C.Outer (small (!pos)) y ∧
      |R.input (large pos) + R.row.step pos - s| ≤ R.row.size by
    obtain ⟨s, y, hs, hy, hg⟩ := h
    exact ⟨s, y, hs, hy, hg, by linarith [R.d_upper]⟩
  rcases B.alternative he hd (!pos) with h | h
  · exact R.extra_both hd pos h.1
  · exact R.extra_tracked hd pos hl h.1 (B.ent_inc _ h.2.2).1

/-! ### Following an arbitrary strip suffix

Both paths and the comparison at every vertex (including the last) are
recorded. The suffix on the right is fixed before choosing a move on the left. -/

def FollowsStrip (m : ℝ) : List Row → ℝ → ℝ → ℝ → ℝ → Prop
  | [], p, q, x, y => p=x ∧ q=y ∧ m < |p - q| ∧ |p - q| < Nval - m
  | a :: rs, p, q, x, y => m < |p - q| ∧ |p - q| < Nval - m ∧
      ∃ b c, a.Legal p b ∧ a.Legal q c ∧ (a.Legal p c → b=c) ∧
        FollowsStrip m rs (p + a.step b) (q + a.step c) x y

theorem FollowsStrip.last {m x : ℝ} {rs : List Row} (h : FollowsStrip m rs p q x y) :
    m < |x - y| ∧ |x - y| < Nval - m := by
  induction rs generalizing p q with
  | nil => obtain ⟨rfl, rfl, h⟩ := h; exact h
  | cons _ _ ih =>
    obtain ⟨_, _, _, _, _, _, _, h⟩ := h
    exact ih h

theorem follow_other_step {a : Row} {m : ℝ} {c : Bool} (hd : a.size ≤ Nval)
    (hp : InStrip p) (hq : InStrip q) (hc : a.Legal q c)
    (hl : m < |p - q|) (hu : |p - q| < Nval - m) :
    ∃ b, a.Legal p b ∧ (a.Legal p c → b=c) ∧
      |p + a.step b - (q + a.step c)| < Nval - m := by
  by_cases h : a.Legal p c
  · exact ⟨c, h, fun _ => rfl, by rwa [add_sub_add_right_eq_sub]⟩
  have hi : a.Legal p (!c) ∧ Inward p q (!c) := by
    unfold Row.size at hd
    cases c
    · rw [Row.legal_down hp] at h
      rw [Row.legal_down hq] at hc
      exact ⟨(Row.legal_up hp).mpr (by linarith), show p ≤ q by linarith⟩
    · rw [Row.legal_up hp] at h
      rw [Row.legal_up hq] at hc
      exact ⟨(Row.legal_down hp).mpr (by linarith), show q ≤ p by linarith⟩
  refine ⟨!c, hi.1, fun e => (h e).elim, ?_⟩
  have e := inward_distance a hi.2
  rw [Bool.not_not] at e
  rw [e, abs_lt]; constructor <;> linarith [a.size_nonneg]

theorem follow_strip {m : ℝ} (hi : i ≤ C.n) (hp : C.Prefix i t p) (hq : C.Suffix i q y)
    (hm : m ≤ C.Phi (t + y)) (hu : |p - q| < Nval - m) :
    ∃ x, C.Suffix i p x ∧ FollowsStrip m (C.body.drop i) p q x y := by
  induction hi using Nat.decreasingInduction generalizing p q with
  | self =>
    have hl := hm.trans_lt (C.splice hp.bridge hq)
    unfold Suffix n at hq ⊢
    rw [List.drop_length] at hq ⊢
    exact ⟨p,.nil hp.2, rfl, hq.1, hl, hu⟩
  | of_succ i hi ih =>
    have hl := hm.trans_lt (C.splice hp.bridge hq)
    unfold Suffix at hq ⊢
    rw [List.drop_eq_getElem_cons hi] at hq ⊢
    obtain ⟨hq, c, hc⟩ := run_cons.mp hq
    obtain ⟨b, hb, hs, hd⟩ := follow_other_step (C.size_bounds i hi).2 hp.2 hq
      (show C.body[i].Legal q c from hc.start) hl hu
    obtain ⟨x, hx, hf⟩ := ih (C.prefix_step hi hp hb) hc hd
    exact ⟨x,.cons hp.2 b hx, hl, hu, b, c, hb, hc.start, hs, hf⟩

/-- The splice threshold using the actual endpoint of the extra path. -/
def mXi (C : TwoRefContext) (ξ : ℝ) := Qval + min (ξ - C.r) (-C.f - ξ)

theorem extra_endpoint {pos : Bool} (hy : InStrip y) (ho : C.Outer (small (!pos)) y) :
    ∃ ξ, face pos y = Hval - 2 + ξ ∧ -C.f < ξ ∧ ξ ≤ 2 ∧
      Qval - 4 ≤ C.mXi ξ ∧ C.mXi ξ ≤ Qval ∧ C.mXi ξ = C.Phi (large pos + y) := by
  unfold Outer at ho
  rw [← face_abs pos, face_add, face_other] at ho
  have he := (face_strip pos hy).bounds
  let ξ := face pos y - (Hval - 2)
  have hy' : face pos y = Hval - 2 + ξ := by unfold ξ; ring
  have hl : -C.f < ξ := by rcases lt_abs.mp ho with h | h <;> linarith [C.f_lt]
  have hu : ξ ≤ 2 := by linarith
  refine ⟨ξ, hy', hl, hu, ?_, ?_, ?_⟩
  · rw [mXi, add_min, le_min_iff]
    constructor <;> linarith [C.f_lt, C.f_add_r]
  · unfold mXi
    linarith [min_le_left (ξ - C.r) (-C.f - ξ), min_le_right (ξ - C.r) (-C.f - ξ), C.f_add_r]
  · rw [phi_eq_min, ← face_abs pos, face_add, face_large, abs_of_pos (by linarith [C.f_lt]),
      mXi, add_min]
    congr 1 <;> linarith

theorem followed_lower {pos : Bool} {ξ x : ℝ}
    (hy : face pos y = Hval - 2 + ξ) (hl : -C.f < ξ) (hg : |x - y| < Nval - C.mXi ξ) :
    -Qval - 6 < face pos x := by
  rw [← face_abs_sub pos, abs_lt, mXi] at hg
  have h : -4 < ξ + min (ξ - C.r) (-C.f - ξ) := by
    rw [add_min, lt_min_iff]; constructor <;> linarith [C.f_add_r, C.f_lt]
  linarith

theorem outer_phi {pos : Bool} {x : ℝ} (hx : InStrip x) (hl : -Qval - 6 < face pos x)
    (ho : C.Outer (large pos) x) :
    Qval + 4 - C.f < |x + small pos| ∧ |x + small pos| < Qval + 8 ∧
      qval - 6 < C.Phi (small pos + x) := by
  unfold Outer at ho
  rw [← face_abs pos, face_add, face_large] at ho
  have he := (face_strip pos hx).bounds
  have h : face pos x < -Qval - 2 + C.f := by
    rcases lt_abs.mp ho with h | h <;> linarith [C.f_lt]
  have hb : Qval + 4 - C.f < |x + small pos| ∧ |x + small pos| < Qval + 8 := by
    rw [← face_abs pos, face_add, face_small, abs_of_neg (by linarith [C.f_lt])]
    constructor <;> linarith
  refine ⟨hb.1, hb.2, ?_⟩
  rw [phi_eq_min, add_comm (small pos), lt_min_iff]
  constructor <;> linarith [C.f_add_r, C.f_lt]

namespace RowMark
variable (R : C.RowMark)

theorem follow_large (pos : Bool) (hl : R.row.size < R.excGap pos) {s y : ℝ}
    (hy : C.Suffix (R.idx + 1) s y) (ho : C.Outer (small (!pos)) y)
    (hgap : |R.input (large pos) + R.row.step pos - s| ≤ R.row.size)
    (hd : R.row.size < Nval - Qval) :
    ∃ x, C.Suffix (R.idx + 1) (R.input (large pos) + R.row.step pos) x ∧
      -Qval - 6 < face pos x ∧
      (|large pos + x| < C.r ∨ C.Outer (large pos) x) := by
  obtain ⟨ξ, he, hξ, _, _, hu, hm⟩ := extra_endpoint hy.2 ho
  have hp := C.prefix_step R.hi (R.controlled (large_mesh pos)).path (R.large_legal pos hl)
  obtain ⟨x, hx, hf⟩ := follow_strip R.hi hp hy hm.le (by linarith)
  refine ⟨x, hx, followed_lower he hξ hf.last.2, ?_⟩
  exact C.endpoint_alternative (by simpa using hp.append hx)

theorem no_large_decrease (hd : Hval + 23 < R.row.size) (pos : Bool) (hl : R.row.size < R.excGap pos)
    {s y : ℝ} (hy : C.Suffix (R.idx + 1) s y) (ho : C.Outer (small (!pos)) y)
    (hgap : |R.input (large pos) + R.row.step pos - s| ≤ R.row.size)
    (hd' : R.row.size < Nval - Qval) : False := by
  obtain ⟨x, hx, hlo, ha⟩ := R.follow_large pos hl hy ho hgap hd'
  have h := R.row.size_nonneg.trans_lt hl
  have he := R.exit_exception hd pos (hl.trans_le (le_abs_self _))
  rw [abs_of_pos h] at he
  have hin := R.large_in pos hl
  have hs := (R.controlled (small_mesh pos)).path
  rcases ha with hc | ho'
  · have hb := C.central_bridge R.hi hs hin hx hc
      ((large_mesh pos).1.dist (small_mesh pos).1)
    change rho (large pos - small pos) - 4 <
      |(|R.input (small pos) - R.input (large pos)| - R.row.size)| at hb
    rw [rho_sub_comm, exc_rho, ← R.abs_excGap, abs_of_pos h, abs_of_pos (sub_pos.mpr hl)] at hb
    linarith
  · have hb := C.splice (C.bridge_step R.hi hs (!pos)) hx
    change C.Phi (small pos + x) <
      |R.input (small pos) + R.row.step (!pos) - (R.input (large pos) + R.row.step pos)| at hb
    rw [bridge_distance R.row hin, ← R.abs_excGap, abs_of_pos h, abs_of_pos (sub_pos.mpr hl)] at hb
    linarith [(outer_phi hx.2 hlo ho').2.2]
end RowMark

/-- The exit of any consecutive positive-to-negative block is final or
has signed deviation in the half-open interval (-20, 23]. -/
theorem exit_is_final_or_close (B : C.BlockContext) :
    B.exitMark = .final ∨ ∃ idx hi hm, B.exitMark = .row idx hi hm ∧
      -20 < C.body[idx].size - Hval ∧ C.body[idx].size - Hval ≤ 23 := by
  rcases B.exit with he | ⟨idx, hi, hm, he⟩
  · exact .inl he
  let R : C.RowMark := ⟨idx, hi, hm⟩
  refine .inr ⟨idx, hi, hm, he, R.tau_gt, ?_⟩
  change R.row.size - Hval ≤ 23
  by_contra! hn
  have hd : Hval + 23 < R.row.size := by linarith
  obtain ⟨pos, hl, _⟩ := B.exit_decrease (R := R) he hd
  obtain ⟨s, y, hy, ho, hgap, hd'⟩ := B.extra_strip (R := R) he hd pos hl
  exact R.no_large_decrease hd pos hl hy ho hgap hd'

end TwoRefContext
end C95

