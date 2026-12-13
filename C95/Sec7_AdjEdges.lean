module

public import C95.Sec6_ExitInv

/-! §7. Entrance increments, adjacent comparisons and localization.
An arc is oriented in increasing label order. The residue coordinate on
the even grid decreases along that orientation. -/
@[expose] public section
noncomputable section

namespace C95

abbrev RStar : ℝ := Dval + 3 * Tval + 12

theorem RStar_lt : RStar < Qval - 4 := by norm_num [RStar, Dval, Tval, Qval]

def Delta {α : Type*} [Sub α] (f : EvenIdx → α) (i : EvenIdx) := f (i+1) - f i

theorem sum_Delta {α : Type*} [AddCommGroup α] (f : EvenIdx → α) :
    ∑ i, Delta f i = 0 := by
  unfold Delta
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  have hi : Function.Injective (fun i : EvenIdx => i+1) := by
    intro i j h
    have he := congrArg Fin.val h
    simp only [Fin.val_add, show (1 : EvenIdx).val = 1 from rfl] at he
    apply Fin.ext
    omega
  exact Finset.sum_bijective _ ⟨hi, Finite.surjective_of_injective hi⟩ (by simp) (fun _ _ => rfl)

/-- A positive arc shorter than a half-period, with inner mesh endpoints. -/
structure Arc (s t d : ℝ) : Prop where
  left : Mesh s
  right : Mesh t
  il : InnerMesh s
  ir : InnerMesh t
  pos : 0 < d
  short : d < Qval
  step : t + (wrapBit s t : ℝ) * Hval = s + d

namespace Arc
variable {s t u d e : ℝ}

theorem of_tests {c r q v w : ℝ} (hs : TestAt c s v r) (ht : TestAt c t w q)
    (hd : r - q = d) (hp : 0 < d) (hu : d < Qval) : Arc s t d := by
  refine ⟨hs.mesh, ht.mesh, hs.inner, ht.inner, hp, hu, ?_⟩
  obtain ⟨j, hj⟩ := hs.residue
  obtain ⟨l, hl⟩ := ht.residue
  have hm : ModW Hval t (s+d) := ⟨l-j, by rw [Int.cast_sub, sub_mul]; linarith⟩
  have h₁ := abs_le.mp hs.inner.2
  have h₂ := abs_le.mp ht.inner.2
  unfold wrapBit
  split
  next h =>
    rw [Int.cast_one, one_mul]
    have he : ModW Hval (t+Hval) t := ⟨1, by push_cast; ring⟩
    apply (he.trans hm).eq_of_lt
    rw [abs_lt]
    constructor <;> linarith
  next h =>
    rw [Int.cast_zero, zero_mul, add_zero]
    apply hm.eq_of_lt
    rw [abs_lt]
    by_cases ha : 0 < s
    · have hb : 0 ≤ t := le_of_not_gt (fun hh => h ⟨ha, hh⟩)
      constructor <;> linarith
    · constructor <;> linarith

theorem wrap_add (h : Arc s t d) (h' : Arc t u e) (h'' : Arc s u (d+e)) :
    wrapBit s u = wrapBit s t + wrapBit t u := by
  have he : (wrapBit s u : ℝ) = (wrapBit s t : ℝ) + wrapBit t u := by
    linarith [h.step, h'.step, h''.step]
  exact_mod_cast he

theorem distance (h : Arc s t d) : rho (s-t) = d := by
  rw [rho_sub_comm, ← rho_periodic (t-s) (wrapBit s t),
    show t-s + (wrapBit s t : ℝ)*Hval = d by linarith [h.step],
    rho_eq_abs (by rw [abs_of_pos h.pos]; exact h.short.le), abs_of_pos h.pos]

theorem windows (hs : Mesh s) (is : InnerMesh s) :
    (0 < s ∧ Window true s) ∨ (s < 0 ∧ Window true (s + Qval)) := by
  rcases hs.1.cases with e | e
  · have hp : 0 < s := by linarith
    exact .inl ⟨hp, Half.of_pos hs hp, fun _ => by simpa [InnerMesh, abs_of_pos hp] using is⟩
  · have hn : s < 0 := by linarith
    rw [InnerMesh, abs_of_neg hn] at is
    exact .inr ⟨hn, Half.of_neg hs hn, fun _ => by constructor <;> linarith⟩

end Arc

namespace TwoRefContext
variable {C : TwoRefContext} {s t u d e : ℝ}

namespace RowMark
variable (R : C.RowMark)

/-- The two orientations of a cross comparison. -/
private theorem cross_bounds (hσ : R.markSign = 1) (hs : Window true s)
    (ht : Window true t) (he : s + (Qval-t) = d) (hd : d < Qval) (a : Bool) :
    let r := W R.row / 2 - (R.lift a t - R.lift (!a) s)
    (d ≤ Dval → d + k R.row / 2 - 3 * liftErr R.row true ≤ r ∧
      r ≤ d + 3 * k R.row + 12) ∧ r ≤ d + 5 * k R.row + 65 := by
  have hst : s < t := by linarith
  have hts : |t-s| = t-s := abs_of_pos (by linarith)
  have el := abs_le.mp (R.paired hs)
  have er := abs_le.mp (R.paired ht)
  have h₁ := R.FG_bound ht hs
  have h₂ := R.FG_bound hs ht
  rw [hts, abs_le] at h₁
  rw [abs_sub_comm s, hts, abs_le] at h₂
  dsimp only
  constructor
  · intro h
    obtain ⟨b,hb⟩ := R.inner_span hs ht (he.trans_le h)
    rw [hσ, one_mul] at hb
    simp only [span, penalty, ite_true] at hb
    simp only [liftErr, loss, ite_true] at el er h₁ h₂ ⊢
    unfold W
    cases a <;> cases b <;>
      simp only [inc, lift, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ite_false, ite_true] at hb ⊢ <;> constructor <;> linarith
  · obtain ⟨b, hb⟩ := R.some_span (.full .left) (.full .right) (by norm_num [Qval])
    have hpos := R.outer_margin b
    rw [hσ, one_mul] at hpos
    rw [abs_of_pos (by linarith : 0 < R.inc b 2 (Qval-2))] at hb
    have hl := R.lift_bound b (.full hs.1) (.full .left)
    have hr := R.lift_bound b (.full .right) (.full ht.1)
    rw [abs_le, abs_of_nonneg (by linarith [hs.1.1] : 0 ≤ s-2)] at hl
    rw [abs_le, abs_of_nonneg (by linarith [ht.1.1] : 0 ≤ Qval-2-t)] at hr
    simp only [span, penalty, liftErr, loss, Bool.false_eq_true, ite_false, ite_true] at hl hr hb el er
    have hbt : Qval - d - 4 * k R.row - 53 ≤ R.lift b t - R.lift b s := by
      unfold inc at hb
      rw [← he]
      have hh := sub_le_sub hb (add_le_add hl.2 hr.2)
      ring_nf at hh ⊢
      exact hh
    unfold W
    cases a <;> cases b <;>
      simp only [lift, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ite_false, ite_true] at hbt ⊢ <;> linarith only [hbt, el, er]

theorem arc_bounds (hσ : R.markSign = 1) (h : Arc s t d) :
    let r := R.V t - R.V s + (wrapBit s t : ℝ) * W R.row
    (d ≤ Dval → |r| ≤ RStar ∧ (s * t < 0 →
      d + k R.row / 2 - 3 * liftErr R.row true ≤ r ∧ r ≤ d + 3 * k R.row + 12)) ∧
    r ≤ d + 5 * k R.row + 65 := by
  have hn := R.k_nonneg
  have hu := R.k_le
  have hp := h.pos
  have he := h.step
  have hnV {x : ℝ} (hx : x < 0) : R.V x = R.G (x+Qval) - W R.row / 2 := by
    rw [V, ite_eq_right hx.not_gt, hσ, one_mul]
  have same (r : ℝ) (hr : |r| ≤ d + 2 * liftErr R.row true) (h₀ : 0 ≤ s*t) :
      (d ≤ Dval → |r| ≤ RStar ∧ (s*t < 0 →
        d + k R.row / 2 - 3 * liftErr R.row true ≤ r ∧ r ≤ d + 3 * k R.row + 12)) ∧
      r ≤ d + 5 * k R.row + 65 := by
    simp only [liftErr, loss, ite_true] at hr
    exact ⟨fun hD => ⟨by unfold RStar; linarith, fun he => (h₀.not_gt he).elim⟩,
      by linarith [le_abs_self r]⟩
  have cross (r : ℝ) (hr : d ≤ Dval → d + k R.row / 2 - 3 * liftErr R.row true ≤ r ∧
      r ≤ d + 3 * k R.row + 12) (hD : d ≤ Dval) : |r| ≤ RStar := by
    have hh := hr hD
    simp only [liftErr, loss, ite_true] at hh
    unfold RStar Dval
    unfold Dval at hD
    rw [abs_le]; constructor <;> linarith
  dsimp only
  rcases Arc.windows h.left h.il with ⟨ps,hs⟩ | ⟨ns,hs⟩ <;>
    rcases Arc.windows h.right h.ir with ⟨pt,ht⟩ | ⟨nt,ht⟩
  · simp only [wrapBit, pt.not_gt, and_false, ite_false, Int.cast_zero, zero_mul, add_zero] at he ⊢
    rw [R.V_pos hs.1, R.V_pos ht.1]
    apply same _ _ (mul_nonneg ps.le pt.le)
    simpa only [show t-s = d by linarith, abs_of_pos hp] using R.F_bound ht hs
  · simp only [wrapBit, ps, nt, and_self, ite_true, Int.cast_one, one_mul] at he ⊢
    rw [R.V_pos hs.1, hnV nt, show R.G (t+Qval) - W R.row / 2 - R.F s + W R.row =
      W R.row / 2 - (R.F s - R.G (t+Qval)) by ring]
    have hh := R.cross_bounds hσ ht hs (d := d) (by linarith) h.short true
    exact ⟨fun hD => ⟨cross _ hh.1 hD, fun _ => hh.1 hD⟩, hh.2⟩
  · simp only [wrapBit, ns.not_gt, false_and, ite_false, Int.cast_zero, zero_mul, add_zero] at he ⊢
    rw [hnV ns, R.V_pos ht.1, show R.F t - (R.G (s+Qval) - W R.row / 2) =
      W R.row / 2 - (R.G (s+Qval) - R.F t) by ring]
    have hh := R.cross_bounds hσ ht hs (d := d) (by linarith) h.short false
    exact ⟨fun hD => ⟨cross _ hh.1 hD, fun _ => hh.1 hD⟩, hh.2⟩
  · simp only [wrapBit, ns.not_gt, false_and, ite_false, Int.cast_zero, zero_mul, add_zero] at he ⊢
    rw [hnV ns, hnV nt, sub_sub_sub_cancel_right]
    apply same _ _ (mul_nonneg_of_nonpos_of_nonpos ns.le nt.le)
    simpa only [show (t+Qval)-(s+Qval) = d by linarith, abs_of_pos hp] using R.G_bound ht hs

end RowMark

namespace BlockContext
variable (B : C.BlockContext)

def inc (s t : ℝ) :=
  B.entMark.liftAt t - B.entMark.liftAt s + (wrapBit s t : ℝ) * B.entMark.width

def offset (s : ℝ) : ℤ := Classical.choose (B.entrance_mod s).symm

def turn (s t : ℝ) : ℤ := B.offset t - B.offset s - wrapBit s t

def charge (s t : ℝ) : ℤ := (B.trackPath t).K - (B.trackPath s).K + B.turn s t

theorem inc_eq (s t : ℝ) :
    B.entMark.projection t - B.entMark.projection s =
      B.inc s t + B.entMark.width * (B.turn s t : ℝ) := by
  have hx (v : ℝ) : B.entMark.projection v - B.entMark.liftAt v =
      (B.offset v : ℝ) * B.entMark.width := Classical.choose_spec (B.entrance_mod v).symm
  unfold inc turn
  push_cast
  rw [sub_eq_iff_eq_add.mp (hx t), sub_eq_iff_eq_add.mp (hx s)]
  ring

theorem subdivide (h : Arc s t d) (h' : Arc t u e) (h'' : Arc s u (d+e)) :
    B.inc s u = B.inc s t + B.inc t u ∧
    B.turn s u = B.turn s t + B.turn t u ∧ B.charge s u = B.charge s t + B.charge t u := by
  unfold charge turn inc
  rw [h.wrap_add h' h'', Int.cast_add]
  exact ⟨by ring, by omega, by omega⟩

theorem short_inc (h : Arc s t d) (hd : d ≤ Dval) :
    |B.inc s t| ≤ RStar ∧ (s*t < 0 →
      let κ := B.entMark.width - Hval
      d + κ / 2 - 3 * (κ / 2 + 4) ≤ B.inc s t ∧ B.inc s t ≤ d + 3 * κ + 12) := by
  have hσ := B.ent_pos
  unfold inc
  rcases B.entrance with he | ⟨i, hi, hm, he⟩ <;> rw [he] at hσ ⊢
  · simp only [Mark.liftAt, Mark.width, sub_self, add_sub_add_left_eq_sub]
    have e₁ : t - s + (wrapBit s t : ℝ) * Hval = d := by linarith [h.step]
    rw [e₁, abs_of_pos h.pos]
    exact ⟨by unfold RStar; linarith, fun _ => by constructor <;> linarith⟩
  · let R : C.RowMark := ⟨i, hi, hm⟩
    rw [show (Mark.row (C := C) i hi hm).width - Hval = k R.row from
      add_sub_cancel_left Hval _]
    exact (R.arc_bounds hσ h).1 hd

theorem long_inc (h : Arc s t d) :
    B.inc s t ≤ d + 5 * (B.entMark.width - Hval) + 65 := by
  have hσ := B.ent_pos
  unfold inc
  rcases B.entrance with he | ⟨i, hi, hm, he⟩ <;> rw [he] at hσ ⊢
  · simp only [Mark.liftAt, Mark.width]
    linarith [h.step]
  · let R : C.RowMark := ⟨i, hi, hm⟩
    rw [show (Mark.row (C := C) i hi hm).width - Hval = k R.row from
      add_sub_cancel_left Hval _]
    exact (R.arc_bounds hσ h).2

theorem turn_bounds (h : Arc s t d) (hd : d ≤ Dval) :
    -1 ≤ B.turn s t ∧ B.turn s t ≤ 1 := by
  have hw : 0 < B.entMark.width := by linarith [B.entrance_width]
  have hh := B.entrance_distance h.right h.left
  rw [B.inc_eq] at hh
  have ha : |(B.turn s t : ℝ)| < 2 := by
    apply lt_of_mul_lt_mul_left _ hw.le
    rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw]
    have hb := abs_le.mp hh
    have hr := abs_le.mp (B.short_inc h hd).1
    rw [abs_lt]
    constructor <;> linarith [RStar_lt, B.entrance_width]
  have he : |B.turn s t| < 2 := by exact_mod_cast ha
  rw [abs_lt] at he
  omega

theorem motion (h : Arc s t d) (hd : d ≤ Dval) :
    let x := B.entMark.projection t - B.entMark.projection s
    (B.turn s t = 0 ∧ |x| ≤ RStar) ∨
    (B.turn s t = 1 ∧ B.entMark.width - RStar ≤ x) ∨
    (B.turn s t = -1 ∧ x ≤ RStar - B.entMark.width) := by
  have hr := abs_le.mp (B.short_inc h hd).1
  have ht := B.turn_bounds h hd
  dsimp only
  rw [B.inc_eq]
  rcases show B.turn s t = 0 ∨ B.turn s t = 1 ∨ B.turn s t = -1 by omega with e | e | e
  · left; simp only [e, Int.cast_zero, mul_zero, add_zero, true_and]; exact abs_le.mpr hr
  · right; left; rw [e, Int.cast_one, mul_one]; exact ⟨rfl, by linarith⟩
  · right; right; rw [e, Int.cast_neg, Int.cast_one, mul_neg, mul_one]; exact ⟨rfl, by linarith⟩

theorem anti_distance (hs : Mesh s) (ht : Mesh t) (is : InnerMesh s) (it : InnerMesh t)
    (h : |s-t| = Qval) :
    let x := B.entMark.projection s - B.entMark.projection t
    Qval - 4 ≤ |x| ∧ |x| ≤ B.entMark.width - (Qval - 4) := by
  rcases B.entrance with he | ⟨i, hi, hm, he⟩ <;> rw [he]
  · simp only [Mark.projection, Mark.width, add_sub_add_left_eq_sub, h]
    norm_num [Hval, Qval]
  · let R : C.RowMark := ⟨i, hi, hm⟩
    have ho : s*t ≤ 0 := by
      rcases antipode_signs hs.1 ht.1 h with ⟨a,b⟩ | ⟨a,b⟩
      · exact mul_nonpos_of_nonneg_of_nonpos a.le b.le
      · exact mul_nonpos_of_nonpos_of_nonneg a.le b.le
    have ha := R.opposite_inner hs ht ho is it
    rw [rho_eq_abs h.le, h] at ha
    exact ⟨ha.1.le, by change |R.x s - R.x t| ≤ W R.row - (Qval - 4); linarith⟩

end BlockContext

/-- Integer form of the strict order indicator in (12). -/
def gtI (x y : ℝ) : ℤ := if y < x then 1 else 0

theorem gtI_cast (x y : ℝ) : (gtI x y : ℝ) = above x y := by
  unfold gtI above Cuts.ind
  split <;> simp_all only [Int.cast_one, Int.cast_zero]

theorem gtI_range (x y : ℝ) : gtI x y = 0 ∨ gtI x y = 1 := by
  unfold gtI; split <;> simp

theorem gtI_flip {x y : ℝ} (h : x ≠ y) : gtI y x = 1 - gtI x y := by
  unfold gtI
  rcases lt_or_gt_of_ne h with e | e <;> simp [e, e.not_gt]

namespace BlockContext
variable (B : C.BlockContext)

theorem int_unique {w : ℝ} {a b : ℤ} (hw : 0 < w)
    (h : |w * (a : ℝ) - w * (b : ℝ)| < w) : a = b := by
  rw [← mul_sub, abs_mul, abs_of_pos hw] at h
  have hu : |(a : ℝ) - b| < 1 := lt_of_mul_lt_mul_left (by rwa [mul_one]) hw.le
  have ha : |a - b| < 1 := by exact_mod_cast hu
  rw [abs_lt] at ha
  omega

/-- Subtracting the width times the order indicator puts either sign
of the gap in the same interval. This handles moving partners as well. -/
theorem shifted_gap {x y m w : ℝ} (h : m ≤ |x-y| ∧ |x-y| ≤ w-m) :
    m-w ≤ x-y-w*(gtI x y : ℝ) ∧ x-y-w*(gtI x y : ℝ) ≤ -m := by
  unfold gtI
  split
  next e => rw [abs_of_pos (by linarith)] at h
            rw [Int.cast_one, mul_one]; constructor <;> linarith
  next e => rw [abs_of_nonpos (by linarith)] at h
            rw [Int.cast_zero, mul_zero]; constructor <;> linarith

/-- Hold the exact antipode of either endpoint fixed. -/
theorem fixed_partner (h : Arc s t d) (hd : d ≤ Dval) (hu : Mesh u) (iu : InnerMesh u)
    (ha : |s-u| = Qval ∨ |t-u| = Qval) :
    gtI (B.entMark.projection t) (B.entMark.projection u) -
      gtI (B.entMark.projection s) (B.entMark.projection u) = B.turn s t := by
  have h₁ := B.entrance_distance h.left hu
  have h₂ := B.entrance_distance h.right hu
  have he := B.inc_eq s t
  have hr := abs_le.mp (B.short_inc h hd).1
  have hw : 0 < B.entMark.width := by linarith [B.entrance_width]
  apply int_unique hw
  rw [Int.cast_sub, mul_sub, abs_lt]
  rcases ha with e | e
  · have hl := shifted_gap (B.anti_distance h.left hu h.il iu e)
    have ht := shifted_gap (w := B.entMark.width) (m := 0)
      ⟨abs_nonneg _, by simpa using h₂⟩
    constructor <;> linarith only [hl, ht, he, hr, RStar_lt]
  · have hl := shifted_gap (w := B.entMark.width) (m := 0)
      ⟨abs_nonneg _, by simpa using h₁⟩
    have ht := shifted_gap (B.anti_distance h.right hu h.ir iu e)
    constructor <;> linarith only [hl, ht, he, hr, RStar_lt]

theorem fixed_charge (h : Arc s t d) (hd : d ≤ Dval) (hu : Mesh u) (iu : InnerMesh u)
    (ha : |s-u| = Qval ∨ |t-u| = Qval) (h₁ : B.CountIdentity s u) (h₂ : B.CountIdentity t u) :
    B.charge s t = gtI (B.trackPath t).z (B.trackPath u).z -
      gtI (B.trackPath s).z (B.trackPath u).z := by
  unfold CountIdentity at h₁ h₂
  unfold charge
  rw [← B.fixed_partner h hd hu iu ha]
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_add, Int.cast_sub, gtI_cast]
  linarith

end BlockContext

namespace ExitData
variable {B : C.BlockContext} (D : ExitData B) (i : EvenIdx)

def r := B.inc (D.t i) (D.t (i+1))
def a := B.turn (D.t i) (D.t (i+1))
def kEdge := B.charge (D.t i) (D.t (i+1))
def Fstar := gtI (D.z i) (D.z (i+13))

theorem arc : Arc (D.t i) (D.t (i+1)) Dval :=
  ⟨D.mesh i, D.mesh _, D.inner i, D.inner _, by norm_num [Dval],
    by norm_num [Dval, Qval], D.grid.next_t i⟩

theorem delta_x : Delta D.x i = D.r i + B.entMark.width * (D.a i : ℝ) := B.inc_eq _ _
theorem k_eq : D.kEdge i = Delta D.K i + D.a i := rfl
theorem a_bounds : -1 ≤ D.a i ∧ D.a i ≤ 1 := B.turn_bounds (D.arc i) le_rfl
theorem a_cases : D.a i = -1 ∨ D.a i = 0 ∨ D.a i = 1 := by
  have := D.a_bounds i
  omega

theorem r_bound : |D.r i| ≤ RStar := (B.short_inc (D.arc i) le_rfl).1
theorem cut_bounds (h : D.t i * D.t (i+1) < 0) :
    let κ := B.entMark.width - Hval
    Dval + κ/2 - 3 * (κ/2+4) ≤ D.r i ∧ D.r i ≤ Dval + 3*κ + 12 :=
  (B.short_inc (D.arc i) le_rfl).2 h

theorem sum_r : ∑ i, D.r i = B.entMark.width := by
  have hw : ∑ i, (wrapBit (D.t i) (D.t (i+1)) : ℝ) = 1 := by
    have he (i : EvenIdx) :
        Delta D.t i + (wrapBit (D.t i) (D.t (i+1)) : ℝ)*Hval = Dval := by
      unfold Delta; linarith [(D.arc i).step]
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
    rw [Finset.sum_add_distrib, sum_Delta, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    norm_num [Dval, Hval] at h
    linarith
  change ∑ i, (Delta (fun j => B.entMark.liftAt (D.t j)) i +
    (wrapBit (D.t i) (D.t (i+1)) : ℝ) * B.entMark.width) = _
  rw [Finset.sum_add_distrib, sum_Delta, ← Finset.sum_mul, hw, zero_add, one_mul]

theorem sum_a : ∑ i, D.a i = -1 := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => D.delta_x i)
  rw [sum_Delta, Finset.sum_add_distrib, D.sum_r, ← Finset.mul_sum] at h
  have hw : B.entMark.width ≠ 0 := by linarith [B.entrance_width]
  have e : ∑ i, (D.a i : ℝ) = -1 := by
    apply mul_left_cancel₀ hw
    linarith
  exact_mod_cast e

theorem sum_k : ∑ i, D.kEdge i = -1 := by
  simp only [D.k_eq, Finset.sum_add_distrib, sum_Delta, D.sum_a, zero_add]


theorem anti_x :
    Qval - 4 ≤ |D.x i - D.x (i+13)| ∧
    |D.x i - D.x (i+13)| ≤ B.entMark.width - (Qval-4) :=
  B.anti_distance (D.mesh i) (D.mesh _) (D.inner i) (D.inner _) (D.test i).dist

theorem next_anti : i + 1 + 13 = i + 13 + 1 := by
  apply Fin.ext
  simp only [Fin.val_add, show (1 : EvenIdx).val = 1 from rfl, show (13 : EvenIdx).val = 13 from rfl]
  omega

theorem paired_entrance :
    gtI (D.x (i+1)) (D.x (i+13+1)) - gtI (D.x i) (D.x (i+13)) =
      D.a i - D.a (i+13) := by
  have h₁ := BlockContext.shifted_gap (D.anti_x i)
  have h₂ := BlockContext.shifted_gap (D.anti_x (i+1))
  rw [next_anti] at h₂
  have he := D.delta_x i
  have hf := D.delta_x (i+13)
  unfold Delta at he hf
  apply BlockContext.int_unique (by linarith [B.entrance_width] : 0 < B.entMark.width)
  simp only [Int.cast_sub, mul_sub, abs_lt]
  constructor <;> linarith only [h₁, h₂, he, hf, abs_le.mp (D.r_bound i),
    abs_le.mp (D.r_bound (i+13)), RStar_lt]

theorem no_two_jumps (ha : D.a i ≠ 0) : D.a (i+13) = 0 := by
  have he := D.paired_entrance i
  have hg := gtI_range (D.x (i+1)) (D.x (i+13+1))
  have hh := gtI_range (D.x i) (D.x (i+13))
  have ha₁ := D.a_bounds i
  have ha₂ := D.a_bounds (i+13)
  by_contra hb
  have h₁ := D.delta_x i
  have h₂ := D.delta_x (i+13)
  unfold Delta at h₁ h₂
  have h₃ : |D.x (i+1) - D.x (i+13)| ≤ B.entMark.width :=
    B.entrance_distance (D.mesh _) (D.mesh _)
  have h₄ : |D.x (i+13+1) - D.x i| ≤ B.entMark.width :=
    B.entrance_distance (D.mesh _) (D.mesh _)
  have h₅ := le_abs.mp (D.anti_x i).1
  have eq : D.a i = D.a (i+13) := by omega
  rw [← eq] at h₂
  rcases show D.a i = 1 ∨ D.a i = -1 by omega with a' | a' <;>
    simp only [a', Int.cast_neg, Int.cast_one, mul_neg, mul_one] at h₁ h₂ <;>
    rcases h₅ with h | h <;> linarith only [h, h₁, h₂, abs_le.mp h₃, abs_le.mp h₄,
      abs_le.mp (D.r_bound i), abs_le.mp (D.r_bound (i+13)), RStar_lt]

theorem anti_count : D.Fstar i - gtI (D.x i) (D.x (i+13)) = D.K i - D.K (i+13) := by
  apply Int.cast_injective (α := ℝ)
  simp only [Fstar, Int.cast_sub, gtI_cast]
  exact (D.antipodal_comparison i).2

/-- Paired identity (22). -/
theorem paired : D.kEdge i - D.kEdge (i+13) = Delta D.Fstar i := by
  have h := D.anti_count (i+1)
  rw [next_anti] at h
  rw [k_eq, k_eq]
  unfold Delta
  have := D.anti_count i
  have := D.paired_entrance i
  omega

end ExitData

section Backward
variable {B : C.BlockContext} (E : ExitInversion B) {v q w y : ℝ}

/-- The change at the entrance of a single backward walk. -/
def BlockContext.straddle (B : C.BlockContext) (s t y : ℝ) :=
  gtI (B.entMark.projection t) (B.runBlockBackward y 0) -
    gtI (B.entMark.projection s) (B.runBlockBackward y 0)

theorem ExitInversion.start_gap (hs : TestAt E.Cphase s u v) (b : Bool) (hy : InStrip y) :
    Qval - E.lam u b - |y - yTest v b| <
      |B.entMark.projection s - B.runBlockBackward y 0| := by
  have h := E.fixed_gap hs b (B.track_prefix hs.mesh) (B.track_spec hs.mesh).1
    (B.backward_spec hy).1 0 (Nat.zero_le _)
  rwa [B.track_start, B.backward_end] at h

theorem straddle_motion {x z g m : ℝ} (hx : m < |x-g|) (hz : m < |z-g|)
    (hb : gtI z g - gtI x g ≠ 0) :
    (gtI z g - gtI x g = 1 ∧ 2*m < z-x) ∨ (gtI z g - gtI x g = -1 ∧ z-x < -(2*m)) := by
  unfold gtI at hb ⊢
  by_cases hz₁ : g < z <;> by_cases hx₁ : g < x <;> norm_num [hz₁, hx₁] at hb <;> norm_num [hz₁, hx₁]
  · rw [abs_of_nonpos (by linarith)] at hx
    rw [abs_of_pos (by linarith)] at hz
    linarith
  · rw [abs_of_pos (by linarith)] at hx
    rw [abs_of_nonpos (by linarith)] at hz
    linarith

/-- Formula (23) for any two admissible tests of the same walk, including subedges. -/
theorem ExitInversion.backward_edge (h : Arc s t d) (hd : d ≤ Dval)
    (hs : TestAt E.Cphase s u v) (ht : TestAt E.Cphase t w q) (b c : Bool)
    (hy : InStrip y) (hl : E.lam u b + |y - yTest v b| ≤ Tval/2)
    (hr : E.lam w c + |y - yTest q c| ≤ Tval/2) :
    B.charge s t = gtI (B.trackPath t).z y - gtI (B.trackPath s).z y +
      B.turn s t - B.straddle s t y ∧
    (B.straddle s t y = 0 ∨ B.straddle s t y = B.turn s t) := by
  constructor
  · apply Int.cast_injective (α := ℝ)
    simp only [BlockContext.charge, BlockContext.straddle, Int.cast_sub, Int.cast_add, gtI_cast]
    linarith only [E.shared_test hs b hy hl, E.shared_test ht c hy hr]
  by_cases hb : B.straddle s t y = 0
  · exact .inl hb
  right
  have hs' : hStar < |B.entMark.projection s - B.runBlockBackward y 0| :=
    by linarith [E.start_gap hs b hy]
  have ht' : hStar < |B.entMark.projection t - B.runBlockBackward y 0| :=
    by linarith [E.start_gap ht c hy]
  have h₁ := RStar_lt
  have h₂ := B.entrance_width
  rcases straddle_motion hs' ht' hb with ⟨he,hm⟩ | ⟨he,hm⟩ <;>
    unfold BlockContext.straddle <;> rw [he] <;>
    rcases B.motion h hd with ⟨ha,ha'⟩ | ⟨ha,ha'⟩ | ⟨ha,ha'⟩ <;>
    first | exact ha.symm | linarith [abs_le.mp ha'] | linarith

theorem test_shift (v q : ℝ) (b : Bool) : yTest v b - yTest q b = v-q := by
  cases b <;> simp [yTest]

theorem test_mem (hv : |v| ≤ Qval) (b : Bool) : InStrip (yTest v b) := by
  rw [abs_le] at hv
  cases b <;> simp only [yTest, ite_true, Bool.false_eq_true, ite_false, InStrip, abs_le] <;>
    constructor <;> linarith

theorem test_stable {x : ℝ} (hs : Qval-ellVal < |x-yTest v true|)
    (hl : Qval-ellVal < |x-yTest v false|) (b : Bool) (hy : |y-yTest v b| < Qval-ellVal) :
    gtI x y = gtI x (yTest v b) := by
  have hh : Qval - ellVal < |x-yTest v b| := by cases b <;> assumption
  unfold gtI
  rw [abs_lt] at hy
  rcases lt_abs.mp hh with h | h
  · rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]

/-- Moving a test by up to the radius in (27) preserves the count identity. -/
theorem ExitInversion.near_edge (h : Arc s t d) (hd : d ≤ Dval)
    (hs : TestAt E.Cphase s u v) (ht : TestAt E.Cphase t w q) (b : Bool)
    {p : ℝ} (hp : |p| ≤ Qval) (hl : |p-v| ≤ 3*Dval/2) (hr : |p-q| ≤ 3*Dval/2) :
    B.charge s t =
      gtI (B.trackPath t).z (yTest q b) - gtI (B.trackPath s).z (yTest v b) +
        B.turn s t - B.straddle s t (yTest p b) ∧
    (B.straddle s t (yTest p b) = 0 ∨ B.straddle s t (yTest p b) = B.turn s t) := by
  have hu : 3*Dval/2 + ellVal < Tval/2 := by norm_num [Dval, ellVal, Tval]
  have ha := E.backward_edge h hd hs ht b b (test_mem hp b)
    (by rw [test_shift]; linarith [(E.lam_bounds u b).2])
    (by rw [test_shift]; linarith [(E.lam_bounds w b).2])
  have aux {x l r : ℝ} (hx : TestAt E.Cphase x l r) (hr : |p-r| ≤ 3*Dval/2) :
      gtI (B.trackPath x).z (yTest p b) = gtI (B.trackPath x).z (yTest r b) :=
    test_stable (by linarith [E.end_gap hx true, (E.lam_bounds l true).2])
      (by linarith [E.end_gap hx false, (E.lam_bounds l false).2]) b
      (by rw [test_shift]; linarith)
  rwa [aux hs hl, aux ht hr] at ha

theorem midpoint_bounds {x y : ℝ} (hx : |x| ≤ Qval-142) (hy : |y| ≤ Qval-142)
    (h : x-y ≤ Dval) (h' : y ≤ x) :
    |(x+y)/2| ≤ Qval ∧ |(x+y)/2-x| ≤ Dval/2 ∧ |(x+y)/2-y| ≤ Dval/2 := by
  rw [abs_le] at hx hy
  unfold Dval at h ⊢
  simp only [abs_le]
  constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

end Backward


/-! ### Local tests and contributions in the two open halves -/

def bitI (b : Bool) : ℤ := if b then 1 else 0

namespace ExitData
variable {B : C.BlockContext} (D : ExitData B) (i : EvenIdx)

def flag := bitI (D.o i)
def code (b : Bool) : ℤ :=
  if i.val < 13 then (if b then 0 else 1 - D.flag i)
  else (if b then D.flag i else 1)

def Strong := Hval - w1Val < |Delta D.x i|
def bTest (p : ℝ) (b : Bool) := B.straddle (D.t i) (D.t (i+1)) (yTest p b)
def changeI (b : Bool) := D.code (i+1) b - D.code i b

theorem flag_cases : D.flag i = 0 ∨ D.flag i = 1 := by
  unfold flag bitI; split <;> simp

theorem pos_B (hi : i.val < 13) : 0 < D.Bval i := by
  rcases D.grid.halves i with ⟨_,h,_⟩ | ⟨e,_⟩
  · exact lt_of_lt_of_le (by norm_num) h
  · omega

theorem neg_B (hi : 13 ≤ i.val) : D.Bval i < 0 := by
  rcases D.grid.halves i with ⟨e,_⟩ | ⟨_,_,h⟩
  · omega
  · exact lt_of_le_of_lt h (by norm_num)

theorem pos_z (hi : i.val < 13) :
    (D.flag i = 0 ∧ D.Bval i - ellVal ≤ D.z i ∧ D.z i ≤ D.Bval i + ellVal) ∨
    (D.flag i = 1 ∧ D.z i ≤ D.Bval i - Hval + ellVal) := by
  rcases D.flags i with ⟨e,h,_⟩ | ⟨e,⟨hz,_,hb⟩,_⟩
  · rw [abs_le] at h
    exact .inl ⟨by simp [flag, e, bitI], by linarith, by linarith⟩
  · rw [sgn_pos (D.pos_B i hi), one_mul] at hz
    rw [abs_of_pos (D.pos_B i hi)] at hb
    exact .inr ⟨by simp [flag, e, bitI], by linarith⟩

theorem neg_z (hi : 13 ≤ i.val) :
    (D.flag i = 0 ∧ D.Bval i - ellVal ≤ D.z i ∧ D.z i ≤ D.Bval i + ellVal) ∨
    (D.flag i = 1 ∧ D.Bval i + Hval - ellVal ≤ D.z i) := by
  rcases D.flags i with ⟨e,h,_⟩ | ⟨e,⟨hz,_,hb⟩,_⟩
  · rw [abs_le] at h
    exact .inl ⟨by simp [flag, e, bitI], by linarith, by linarith⟩
  · rw [sgn_neg (D.neg_B i hi), neg_one_mul] at hz
    rw [abs_of_neg (D.neg_B i hi)] at hb
    exact .inr ⟨by simp [flag, e, bitI], by linarith⟩

/-- Table (24), including its full displacement margin. -/
theorem indicator (b : Bool) {y : ℝ} (h : |y - yTest (D.Bval i) b| < Qval - ellVal) :
    gtI (D.z i) y = D.code i b := by
  rw [abs_lt] at h
  by_cases hi : i.val < 13
  · rcases D.pos_z i hi with ⟨hf,hz⟩ | ⟨hf,hz⟩ <;>
      cases b <;> simp [code, hi, hf, gtI, yTest] at h ⊢ <;> linarith
  · rcases D.neg_z i (le_of_not_gt hi) with ⟨hf,hz⟩ | ⟨hf,hz⟩ <;>
      cases b <;> simp [code, hi, hf, gtI, yTest] at h ⊢ <;> linarith

theorem own_indicator (b : Bool) : gtI (D.z i) (yTest (D.Bval i) b) = D.code i b :=
  D.indicator i b (by norm_num [Qval, ellVal])

theorem local_identity (b : Bool) {p : ℝ} (hp : |p| ≤ Qval)
    (hl : |p-D.Bval i| ≤ 3*Dval/2) (hr : |p-D.Bval (i+1)| ≤ 3*Dval/2) :
    D.kEdge i = D.changeI i b + D.a i - D.bTest i p b ∧
      (D.bTest i p b = 0 ∨ D.bTest i p b = D.a i) := by
  have hh := D.inv.near_edge (D.arc i) le_rfl (D.test i) (D.test (i+1)) b hp hl hr
  change D.kEdge i = gtI (D.z (i+1)) (yTest (D.Bval (i+1)) b) -
    gtI (D.z i) (yTest (D.Bval i) b) + D.a i - D.bTest i p b ∧ _ at hh
  rw [D.own_indicator, D.own_indicator] at hh
  exact hh

theorem local_gap (b : Bool) {y : ℝ} (hy : InStrip y)
    (hl : |y-yTest (D.Bval i) b| ≤ Dval/2) :
    (Hval-w1Val)/2 < |D.x i - B.runBlockBackward y 0| := by
  have hh := D.backward_gap i b hy 0 (Nat.zero_le _)
  rw [D.start] at hh
  have hD : Dval/2 < 154 := by norm_num [Dval]
  linarith [(D.lam_bounds i b).2]

/-- Allow different test sides at the two endpoints, as at the Q cut. -/
theorem strong_of_straddle (b c : Bool) {y : ℝ} (hy : InStrip y)
    (hl : |y-yTest (D.Bval i) b| ≤ Dval/2) (hr : |y-yTest (D.Bval (i+1)) c| ≤ Dval/2)
    (h : B.straddle (D.t i) (D.t (i+1)) y ≠ 0) : D.Strong i := by
  unfold Strong Delta
  rw [lt_abs]
  rcases straddle_motion (D.local_gap i b hy hl) (D.local_gap (i+1) c hy hr) h with
    ⟨_,he⟩ | ⟨_,he⟩
  · left; linarith
  · right; linarith

theorem strong_jump (h : D.Strong i) : D.a i ≠ 0 := by
  intro ha
  unfold Strong at h
  rw [D.delta_x, ha, Int.cast_zero, mul_zero, add_zero] at h
  linarith [D.r_bound i, RStar_lt]

theorem local_rules (hi : i.val < 25) (b : Bool) :
    (D.kEdge i = D.changeI i b ∨ D.kEdge i = D.changeI i b + D.a i) ∧
    (¬ D.Strong i → D.kEdge i = D.changeI i b + D.a i) := by
  have he : D.Bval (i+1) = D.Bval i - Dval := by
    simpa only [ite_eq_right hi.ne, add_zero] using D.grid.next_B i
  have hd : 0 < Dval := by norm_num [Dval]
  obtain ⟨hp,hl,hr⟩ := midpoint_bounds (D.test i).bound (D.test (i+1)).bound
    (by linarith) (by linarith)
  have hh := D.local_identity i b hp (by linarith) (by linarith)
  constructor
  · omega
  · intro hn
    have h : D.bTest i ((D.Bval i+D.Bval (i+1))/2) b = 0 := by
      by_contra hs
      exact hn (D.strong_of_straddle i b b (test_mem hp b)
        (by rwa [test_shift]) (by rwa [test_shift]) hs)
    omega

theorem next_val (hi : i.val < 25) : (i+1).val = i.val+1 := by
  rw [Fin.val_add, show (1 : EvenIdx).val = 1 from rfl]
  omega

theorem changes (hi : i.val < 25) :
    D.changeI i false = D.changeI i true ↔ D.flag i = D.flag (i+1) := by
  simp only [changeI, code, next_val i hi, ite_true, Bool.false_eq_true, ite_false]
  split <;> split <;> omega

theorem flag_strong (hi : i.val < 25) (he : D.flag i ≠ D.flag (i+1)) : D.Strong i := by
  by_contra h
  apply he
  rw [← D.changes i hi]
  have hl := (D.local_rules i hi false).2 h
  have hu := (D.local_rules i hi true).2 h
  omega

theorem nonjump_local (hi : i.val < 25) (ha : D.a i = 0) :
    D.flag i = D.flag (i+1) ∧ ∀ b, D.kEdge i = D.changeI i b := by
  refine ⟨by_contra fun h => D.strong_jump i (D.flag_strong i hi h) ha, fun b => ?_⟩
  have := (D.local_rules i hi b).1
  omega

theorem nonjump_interior (hi : i.val < 25) (hc : i.val ≠ 12) (ha : D.a i = 0) :
    D.kEdge i = 0 := by
  obtain ⟨he, hk⟩ := D.nonjump_local i hi ha
  rw [hk false]
  simp only [changeI, code, next_val i hi, he, Bool.false_eq_true, ite_false]
  split <;> split <;> omega

theorem Fstar_pos (hi : i.val < 13) :
    D.Fstar i = (1-D.flag i)*(1-D.flag (i+13)) := by
  have he : D.Bval (i+13) = D.Bval i - Qval :=
    ((D.anti_B i).resolve_right (fun h => (D.pos_B i hi).not_gt h.1)).2
  have hj : 13 ≤ (i+13).val := by
    rw [Fin.val_add, show (13 : EvenIdx).val = 13 from rfl]; omega
  rcases D.pos_z i hi with ⟨hf,hz⟩ | ⟨hf,hz⟩ <;>
    rcases D.neg_z (i+13) hj with ⟨hg,hy⟩ | ⟨hg,hy⟩ <;>
    simp only [Fstar, gtI, hf, hg] <;> split <;> norm_num1
  all_goals linarith

theorem Fstar_neg (hi : 13 ≤ i.val) :
    D.Fstar i = 1-(1-D.flag i)*(1-D.flag (i+13)) := by
  have hj : (i+13).val < 13 := by
    rw [Fin.val_add, show (13 : EvenIdx).val = 13 from rfl]; omega
  have h := D.Fstar_pos (i+13) hj
  unfold Fstar at h ⊢
  rw [even_antipode_twice] at h
  have hn : D.z i ≠ D.z (i+13) := by
    have he := D.antipodal_gap i _ le_rfl
    change Qval-2*ellVal < |D.z i - D.z (i+13)| at he
    intro hh
    rw [hh, sub_self, abs_zero] at he
    linarith
  rw [gtI_flip hn, mul_comm] at h
  omega

theorem interior_pos (hi : i.val < 12) :
    D.kEdge i = if D.o (i+13) then 0 else -Delta D.flag i := by
  have hj : 13 ≤ (i+13).val ∧ (i+13).val < 25 := by
    rw [Fin.val_add, show (13 : EvenIdx).val = 13 from rfl]; omega
  by_cases ha : D.a i = 0
  · rw [D.nonjump_interior i (by omega) (by omega) ha, Delta,
      (D.nonjump_local i (by omega) ha).1, sub_self, neg_zero, ite_self]
  have hn := D.no_two_jumps i ha
  have h := D.paired i
  rw [D.nonjump_interior _ hj.2 (by omega) hn, Delta,
    D.Fstar_pos (i+1) (by rw [next_val i (by omega)]; omega),
    D.Fstar_pos i (by omega), next_anti, ← (D.nonjump_local _ hj.2 hn).1] at h
  cases e : D.o (i+13) <;> simp [Delta, flag, e, bitI] at h ⊢ <;> omega

theorem interior_neg (hi : 13 ≤ i.val) (hj : i.val < 25) :
    D.kEdge i = if D.o (i+13) then 0 else Delta D.flag i := by
  have hp : (i+13).val < 12 := by
    rw [Fin.val_add, show (13 : EvenIdx).val = 13 from rfl]; omega
  by_cases ha : D.a i = 0
  · rw [D.nonjump_interior i hj (by omega) ha, Delta,
      (D.nonjump_local i hj ha).1, sub_self, ite_self]
  have hn := D.no_two_jumps i ha
  have h := D.paired i
  rw [D.nonjump_interior _ (by omega) (by omega) hn, Delta,
    D.Fstar_neg (i+1) (by rw [next_val i hj]; omega),
    D.Fstar_neg i hi, next_anti, ← (D.nonjump_local _ (by omega) hn).1] at h
  cases e : D.o (i+13) <;> simp [Delta, flag, e, bitI] at h ⊢ <;> omega


/-- Near the other cut the lower test at 0 and upper test at 25
share a midpoint, with the same two indicators as height zero. -/
theorem near_zero {y : ℝ} (hy : |y| ≤ Dval/2) :
    gtI (D.z 0) y = 1-D.flag 0 ∧ gtI (D.z 25) y = D.flag 25 := by
  have h₀ : D.Bval 0 = Qval + D.theta - Dval := D.grid.cuts.1
  have h₂ : D.Bval 25 = -Qval + D.theta := D.grid.cuts.2.2.2
  have lo : 142 ≤ D.theta := D.grid.lo
  have hi : D.theta ≤ 164 := D.grid.hi
  rw [abs_le] at hy
  unfold Dval at hy h₀
  constructor
  · rcases D.pos_z 0 (by decide) with ⟨hf,hz⟩ | ⟨hf,hz⟩ <;> simp [gtI, hf] <;> linarith
  · rcases D.neg_z 25 (by decide) with ⟨hf,hz⟩ | ⟨hf,hz⟩ <;> simp [gtI, hf] <;> linarith

theorem other_nonjump (ha : D.a 25 = 0) : D.kEdge 25 = 1-D.flag 0-D.flag 25 := by
  let y := D.theta - Dval/2
  have hy : |y| ≤ Dval/2 := by
    unfold y Dval; rw [abs_le]; constructor <;> linarith [D.grid.lo, D.grid.hi]
  have hd : Dval/2 < 154 := by norm_num [Dval]
  have hm : InStrip y := by unfold InStrip; linarith
  have h₀ : |y-yTest (D.Bval 0) false| = Dval/2 := by
    rw [show D.Bval 0 = Qval + D.theta - Dval from D.grid.cuts.1]
    change |D.theta-Dval/2-(Qval+D.theta-Dval-Qval)| = _
    rw [show D.theta-Dval/2-(Qval+D.theta-Dval-Qval) = Dval/2 by ring,
      abs_of_pos (by norm_num [Dval])]
  have h₂ : |y-yTest (D.Bval 25) true| = Dval/2 := by
    rw [show D.Bval 25 = -Qval + D.theta from D.grid.cuts.2.2.2]
    change |D.theta-Dval/2-(-Qval+D.theta+Qval)| = _
    rw [show D.theta-Dval/2-(-Qval+D.theta+Qval) = -(Dval/2) by ring, abs_neg,
      abs_of_pos (by norm_num [Dval])]
  have hh := D.inv.backward_edge (D.arc 25) le_rfl (D.test 25) (D.test 0) true false hm
    (by change D.lam 25 true + _ ≤ _; linarith [(D.lam_bounds 25 true).2])
    (by change D.lam 0 false + _ ≤ _; linarith [(D.lam_bounds 0 false).2])
  let g := B.straddle (D.t 25) (D.t 0) y
  change D.kEdge 25 = gtI (D.z 0) y - gtI (D.z 25) y + D.a 25 - g ∧
    (g = 0 ∨ g = D.a 25) at hh
  rw [(D.near_zero hy).1, (D.near_zero hy).2] at hh
  omega


end ExitData

/-! ### Localization on the entrance row -/

abbrev K₀ := w1Val - Dval + 4

namespace RowMark
variable (R : C.RowMark)

theorem input_bounds (hs : Mesh s) (ht : Mesh t) (is : InnerMesh s) (it : InnerMesh t) :
    rho (s-t)-4 < |R.input s - R.input t| ∧
    |R.input s - R.input t| < Nval - rho (s-t) + 4 := by
  have h := C.fixed_joint R.hi.le hs ht (C.inner_budget is.2) (C.inner_budget it.2)
  exact ⟨by linarith, by linarith⟩

private theorem large_tau (hk : K₀ < k R.row) : tau R.row = k R.row := by
  have he : 20 < K₀ := by norm_num [K₀, w1Val, Dval]
  have ht := R.tau_gt
  unfold k at *
  rw [abs_of_pos (by rcases lt_abs.mp hk with h|h <;> linarith : 0 < tau R.row)]

/-- The input constraints for two up steps, two down steps, and a mixed pair.
The reverse mixed pair violates the upper bound on jointly tracked inputs. -/
theorem strong_inputs (hs : Mesh s) (ht : Mesh t) (is : InnerMesh s) (it : InnerMesh t)
    (hd : rho (s-t) = Dval) (hk : K₀ < k R.row)
    (hx : Hval-w1Val < R.x s - R.x t) :
    (-w1Val ≤ R.input s ∧ R.input s ≤ p0 R.row) ∨
    (p0 R.row ≤ R.input t ∧ R.input t ≤ w1Val) ∨
    (p0 R.row - k R.row - w1Val ≤ R.input s ∧ R.input s ≤ p0 R.row ∧
      p0 R.row ≤ R.input t ∧ R.input t ≤ p0 R.row + k R.row + w1Val) := by
  have he := R.large_tau hk
  unfold tau Row.size at he
  have h₁ := (R.mem hs).bounds
  have h₂ := (R.mem ht).bounds
  unfold x projVal projBit at hx
  by_cases hu : R.input s < p0 R.row
  · rw [decide_eq_true hu, Row.step_up] at hx
    by_cases hv : R.input t < p0 R.row
    · rw [decide_eq_true hv, Row.step_up] at hx
      exact .inl ⟨by linarith, hu.le⟩
    · rw [decide_eq_false hv, Row.step_down] at hx
      exact .inr (.inr ⟨by linarith, hu.le, le_of_not_gt hv, by linarith⟩)
  · rw [decide_eq_false hu, Row.step_down] at hx
    by_cases hv : R.input t < p0 R.row
    · rw [decide_eq_true hv, Row.step_up] at hx
      have hb := (R.input_bounds hs ht is it).2
      rw [hd] at hb
      unfold K₀ at hk
      linarith [le_abs_self (R.input s - R.input t)]
    · rw [decide_eq_false hv, Row.step_down] at hx
      exact .inr (.inl ⟨le_of_not_gt hv, by linarith⟩)

theorem high_pair {p q : ℝ}
    (hs : Mesh s) (ht : Mesh t) (hp : Mesh p) (hq : Mesh q)
    (is : InnerMesh s) (it : InnerMesh t) (ip : InnerMesh p) (iq : InnerMesh q)
    (h₁ : rho (s-t) = Dval) (h₂ : rho (p-q) = Dval)
    (h₃ : Hval-w1Val < R.x s - R.x t) (h₄ : Hval-w1Val < R.x p - R.x q) :
    rho (s-p) ≤ AStar ∨ rho (t-q) ≤ AStar ∨
    rho (s-q) ≤ 2*w1Val+4 ∨ rho (t-p) ≤ 2*w1Val+4 := by
  by_cases hk : k R.row ≤ K₀
  · left
    have h₅ := abs_le.mp (R.distance hs hq)
    have h₆ := abs_le.mp (R.distance hp ht)
    unfold W at h₅ h₆
    have h₇ := R.projected_lower_inner hs hp is ip
    unfold K₀ Dval at hk
    rcases lt_abs.mp h₇ with h | h <;> linarith
  have hτ := R.large_tau (lt_of_not_ge hk)
  have h₅ := p0_abs R.row
  rw [hτ, max_eq_left R.k_nonneg, abs_le] at h₅
  have h₆ := R.k_le
  have au := (R.input_bounds hs hp is ip).1
  have ad := (R.input_bounds ht hq it iq).1
  have ax := (R.input_bounds hs hq is iq).1
  have ay := (R.input_bounds ht hp it ip).1
  rcases R.strong_inputs hs ht is it h₁ (lt_of_not_ge hk) h₃ with hu | hd | hm <;>
    rcases R.strong_inputs hp hq ip iq h₂ (lt_of_not_ge hk) h₄ with hu' | hd' | hm'
  · left; rcases lt_abs.mp au with h | h <;> linarith
  · right; right; left; rcases lt_abs.mp ax with h | h <;> linarith
  · left; rcases lt_abs.mp au with h | h <;> linarith
  · right; right; right; rcases lt_abs.mp ay with h | h <;> linarith
  · right; left; rcases lt_abs.mp ad with h | h <;> linarith
  · right; left; rcases lt_abs.mp ad with h | h <;> linarith
  · left; rcases lt_abs.mp au with h | h <;> linarith
  · right; left; rcases lt_abs.mp ad with h | h <;> linarith
  · left; rcases lt_abs.mp au with h | h <;> linarith

end RowMark

theorem rho_mod {x y : ℝ} (h : ModW Hval x y) : rho x = rho y := by
  obtain ⟨m, hm⟩ := h
  rw [sub_eq_iff_eq_add'.mp hm, rho_periodic]

namespace ExitData
variable {B : C.BlockContext} (D : ExitData B) (i j : EvenIdx)

def endpoint (high : Bool) :=
  if (D.a i = 1) = (high = true) then i+1 else i

theorem high_low (h : D.Strong i) :
    Hval-w1Val < D.x (D.endpoint i true) - D.x (D.endpoint i false) := by
  have ha := D.strong_jump i h
  have hb := D.a_cases i
  have hx := D.delta_x i
  have hw := B.entrance_width
  have hr := abs_le.mp (D.r_bound i)
  unfold Strong at h
  unfold Delta at h hx
  rcases show D.a i = 1 ∨ D.a i = -1 by omega with e|e <;>
    norm_num [endpoint, e] at hx ⊢ <;> rcases lt_abs.mp h with h|h <;> linarith [RStar_lt]

theorem end_dist : rho (D.t (D.endpoint i true) - D.t (D.endpoint i false)) = Dval := by
  by_cases h : D.a i = 1
  · simp [endpoint, h]; rw [rho_sub_comm]; exact (D.arc i).distance
  · simp [endpoint, h]; exact (D.arc i).distance

theorem init_wrap (h : B.entMark = .init) (hi : D.Strong i) :
    wrapBit (D.t i) (D.t (i+1)) = 1 := by
  unfold Strong Delta x at hi
  rw [h] at hi
  simp only [Mark.projection, add_sub_add_left_eq_sub] at hi
  have he := (D.arc i).step
  unfold wrapBit at he ⊢
  split
  · rfl
  next h =>
    rw [ite_eq_right h, Int.cast_zero, zero_mul, add_zero] at he
    unfold Dval at he
    rcases lt_abs.mp hi with hh|hh <;> linarith

theorem end_pair (hi : D.Strong i) (hj : D.Strong j) :
    let s := D.t (D.endpoint i true)
    let t := D.t (D.endpoint i false)
    let p := D.t (D.endpoint j true)
    let q := D.t (D.endpoint j false)
    rho (s-p) ≤ AStar ∨ rho (t-q) ≤ AStar ∨
    rho (s-q) ≤ 2*w1Val+4 ∨ rho (t-p) ≤ 2*w1Val+4 := by
  have hi' := D.high_low i hi
  have hj' := D.high_low j hj
  unfold x at hi' hj'
  rcases B.entrance with h | ⟨m, hm, hl, h⟩ <;> rw [h] at hi' hj'
  · left
    simp only [Mark.projection, add_sub_add_left_eq_sub] at hi' hj'
    apply (rho_le_abs _).trans
    have h₁ := abs_le.mp (D.inner (D.endpoint i true)).2
    have h₂ := abs_le.mp (D.inner (D.endpoint i false)).2
    have h₃ := abs_le.mp (D.inner (D.endpoint j true)).2
    have h₄ := abs_le.mp (D.inner (D.endpoint j false)).2
    rw [abs_le]; constructor <;> linarith
  · let R : C.RowMark := ⟨m, hm, hl⟩
    exact R.high_pair (D.mesh _) (D.mesh _) (D.mesh _) (D.mesh _)
      (D.inner _) (D.inner _) (D.inner _) (D.inner _) (D.end_dist i) (D.end_dist j) hi' hj'

private theorem move_midpoints (b c : Bool) :
    rho (D.t i-D.t j) ≤ rho (D.t (D.endpoint i b)-D.t (D.endpoint j c)) +
      (if D.a i = D.a j ∧ b = c then 0 else Dval) := by
  let shift (i : EvenIdx) (b : Bool) := if (D.a i = 1) = (b = true) then Dval else 0
  have hm (i : EvenIdx) (b : Bool) :
      ModW Hval (D.t i + shift i b) (D.t (D.endpoint i b)) := by
    unfold endpoint shift
    split
    · exact ⟨wrapBit (D.t i) (D.t (i+1)), by linarith [(D.arc i).step]⟩
    · rw [add_zero]; exact ModW.refl _
  rw [← rho_mod ((hm i b).sub (hm j c)), add_sub_add_comm]
  have hu : |shift i b - shift j c| ≤ if D.a i = D.a j ∧ b = c then 0 else Dval := by
    split
    next he => simp [shift, he.1, he.2]
    · unfold shift; split <;> split <;> norm_num [Dval]
  have hd := abs_le.mp (rho_lipschitz (D.t i-D.t j)
    (D.t i-D.t j + (shift i b - shift j c)))
  rw [sub_add_cancel_left, abs_neg] at hd
  linarith

/-- All midpoints are translated by D/2 from the edge starts. -/
def midpoint := D.t i + Dval/2

theorem localization (hi : D.Strong i) (hj : D.Strong j) :
    rho (D.midpoint i-D.midpoint j) ≤ AStar+Dval ∧
    (D.a i = D.a j → rho (D.midpoint i-D.midpoint j) ≤ AStar) := by
  rw [midpoint, midpoint, add_sub_add_right_eq_sub]
  have hd : 0 < Dval ∧ 2*w1Val+4+Dval ≤ AStar := by norm_num [Dval, w1Val, AStar]
  rcases D.end_pair i j hi hj with h | h | h | h
  · have hh := D.move_midpoints i j true true
    constructor
    · split at hh <;> linarith
    · intro e; rw [ite_eq_left ⟨e, rfl⟩] at hh; linarith
  · have hh := D.move_midpoints i j false false
    constructor
    · split at hh <;> linarith
    · intro e; rw [ite_eq_left ⟨e, rfl⟩] at hh; linarith
  · have hh := D.move_midpoints i j true false
    split at hh <;> constructor <;> first | linarith | intro; linarith
  · have hh := D.move_midpoints i j false true
    split at hh <;> constructor <;> first | linarith | intro; linarith


theorem B_diff : D.Bval i - D.Bval j = ((j.val : ℝ)-i.val)*Dval := by
  unfold Bval EvenGrid.Bval
  ring

theorem midpoint_dist : rho (D.midpoint i-D.midpoint j) =
    min |D.Bval i-D.Bval j| (Hval-|D.Bval i-D.Bval j|) := by
  have h := rho_mod ((D.test i).residue.sub (D.test j).residue)
  rw [sub_sub_sub_cancel_left, rho_sub_comm (D.t j)] at h
  rw [midpoint, midpoint, add_sub_add_right_eq_sub, ← h, rho_eq_min]
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (D.test i).bound, abs_le.mp (D.test j).bound]

theorem strong_steps (hi : D.Strong i) (hj : D.Strong j) :
    (i.val ≤ j.val+6 ∧ j.val ≤ i.val+6) ∨ i.val+20 ≤ j.val ∨ j.val+20 ≤ i.val := by
  have hh := (D.localization i j hi hj).1
  rw [D.midpoint_dist, D.B_diff] at hh
  unfold Dval at hh
  by_contra! h
  have h₁ : (i.val : ℝ) ≤ j.val + 19 := by exact_mod_cast (show i.val ≤ j.val+19 by omega)
  have h₂ : (j.val : ℝ) ≤ i.val + 19 := by exact_mod_cast (show j.val ≤ i.val+19 by omega)
  apply (not_lt.mpr hh)
  rw [lt_min_iff]
  constructor
  · rw [lt_abs]
    rcases show i.val+7 ≤ j.val ∨ j.val+7 ≤ i.val by omega with he | he
    · left
      have h₃ : (i.val : ℝ)+7 ≤ j.val := by exact_mod_cast he
      linarith
    · right
      have h₃ : (j.val : ℝ)+7 ≤ i.val := by exact_mod_cast he
      linarith
  · rw [lt_sub_comm, abs_lt]; constructor <;> linarith

/-- The stronger spacing for drops on a common nonwrapping arc. -/
theorem same_steps (hi : D.Strong i) (hj : D.Strong j) (ha : D.a i = D.a j)
    (hl : i.val ≤ j.val) (hr : j.val ≤ i.val+6) : j.val ≤ i.val+5 := by
  have hh := (D.localization i j hi hj).2 ha
  rw [D.midpoint_dist, D.B_diff] at hh
  by_contra! hn
  have he : (j.val : ℝ) = i.val + 6 := by exact_mod_cast (show j.val = i.val+6 by omega)
  rw [he, add_sub_cancel_left] at hh
  norm_num [Dval, Hval, AStar] at hh

/-- An arc of n whole grid edges, starting at the grid vertex l. -/
def Covers (l n : ℕ) := ∀ i : EvenIdx, D.Strong i →
  (l ≤ i.val ∧ i.val < l+n) ∨ (l ≤ i.val+26 ∧ i.val+26 < l+n)

/-- (25). The grid form of the span argument. With the first strong
edge fixed, all others are at most six places ahead or at least twenty
places ahead. In the latter case start at the first of the far edges. -/
theorem grid_arc : ∃ l n : ℕ, l < 26 ∧ n ≤ 7 ∧ D.Covers l n ∧
    (n : ℝ)*Dval ≤ AStar+2*Dval ∧ (n : ℝ)*Dval < Qval := by
  classical
  by_cases hs : ∃ m : ℕ, ∃ i : EvenIdx, D.Strong i ∧ i.val = m
  · obtain ⟨i,hi,he⟩ := Nat.find_spec hs
    have hmin (j : EvenIdx) (hj : D.Strong j) : i.val ≤ j.val :=
      he.trans_le (Nat.find_min' hs ⟨j,hj,rfl⟩)
    have hcover : ∃ l < 26, D.Covers l 7 := by
      by_cases hf : ∃ m : ℕ, ∃ j : EvenIdx, D.Strong j ∧ i.val+20 ≤ j.val ∧ j.val = m
      · obtain ⟨j,hj,hd,hv⟩ := Nat.find_spec hf
        refine ⟨j.val, j.isLt, fun p hp => ?_⟩
        have h₁ := D.strong_steps i p hi hp
        have h₂ := D.strong_steps j p hj hp
        have h₃ := hmin p hp
        by_cases h₄ : i.val+20 ≤ p.val
        · have h₅ := hv.trans_le (Nat.find_min' hf ⟨p,hp,h₄,rfl⟩)
          omega
        · omega
      · refine ⟨i.val, i.isLt, fun p hp => ?_⟩
        have h₁ := D.strong_steps i p hi hp
        have h₂ := hmin p hp
        have h₃ : ¬ i.val+20 ≤ p.val := fun h => hf ⟨p.val,p,hp,h,rfl⟩
        omega
    obtain ⟨l,hl,hc⟩ := hcover
    exact ⟨l,7,hl,le_rfl,hc,by norm_num [Dval, AStar], by norm_num [Dval, Qval]⟩
  · exact ⟨0,0,by decide,by decide,fun i hi => (hs ⟨i.val,i,hi,rfl⟩).elim,
      by norm_num [Dval,AStar], by norm_num [Qval]⟩

end ExitData
end TwoRefContext
end C95
