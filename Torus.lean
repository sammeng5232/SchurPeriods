import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push

/-
This file adapts the torus estimates of @EugeneDraitsev from Left to Solve.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (see LICENSE).
Source https://github.com/lefttosolve2/open-math-agents/pull/348355
Revision 0dcff864f520421e889831b15ca4bfe463bca45c, proofs/schur-van-der-waerden-hybrid-numbers.lean

Changes for this project include standalone imports, Lean 4.34.1 compatibility,
and extraction of the counting, character sum and sum-free lemmas. The original
point selection, hitting theorem and final interval argument have been removed.
-/

namespace SchurHybrid
open Finset
open scoped ComplexConjugate

abbrev Mode (D L : ℕ) := Fin D → Fin L
abbrev Rows (D L : ℕ) := Fin D → Mode D L × Mode D L
abbrev Point (D Q : ℕ) := Fin D → ZMod Q

variable {B Q D L m : ℕ}

def pivot (i : Fin D) (x y : Mode D L) : Prop :=
  x i ≠ y i ∧ ∀ j, i < j → x j = y j

def nearZero (B Q : ℕ) [NeZero Q] : Finset (ZMod Q) :=
  univ.filter fun z => z.val * B < Q ∨ (Q - z.val) * B < Q

lemma nearZero_bound [NeZero Q] (hb : 0 < B) (hq : B ≤ Q) :
    (nearZero B Q).card * B ≤ 4 * Q := by
  have bound : (nearZero B Q).card ≤ ((range (Q / B + 1)) ∪ Icc (Q - Q / B) Q).card := by
    refine card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective Q).injOn
    intro z hz
    obtain h|h := (mem_filter.mp hz).2
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le hb).mpr h.le)))
    · have h' := (Nat.le_div_iff_mul_le hb).mpr h.le
      exact mem_union_right _ (mem_Icc.mpr ⟨by omega, (ZMod.val_lt z).le⟩)
  have he := bound.trans (card_union_le _ _)
  rw [card_range, Nat.card_Icc] at he
  have hh : (nearZero B Q).card ≤ 2 * (Q / B + 1) := by omega
  refine (Nat.mul_le_mul_right B hh).trans ?_
  nlinarith [Nat.div_mul_le_self Q B]

def form (d : ℕ) (x y : Mode D L) (v : Point D Q) : ZMod Q :=
  ∑ j, (d : ZMod Q) * ((x j).val - ((y j).val : ZMod Q)) * v j

def triangular (d : ℕ) (I : Finset (Fin D)) (g : Rows D L)
    (v : Point D Q) : Point D Q :=
  fun i => if i ∈ I then form d (g i).1 (g i).2 v else v i

lemma triangular_injective [Fact Q.Prime] {d : ℕ} (hd : 0 < d) (hd' : d < Q) (hl : L ≤ Q)
    {I : Finset (Fin D)} {g : Rows D L} (hg : ∀ i ∈ I, pivot i (g i).1 (g i).2) :
    Function.Injective (triangular (Q := Q) d I g) := by
  intro v w he
  by_contra hn
  let s := univ.filter fun i => v i ≠ w i
  have ns : s.Nonempty := by
    by_contra! h
    exact hn (funext fun i => by
      by_contra hi
      have : i ∈ s := mem_filter.mpr ⟨mem_univ _, hi⟩
      simp [h] at this)
  let i := s.min' ns
  have hi : v i ≠ w i := (mem_filter.mp (s.min'_mem ns)).2
  have eq := congrFun he i
  by_cases hI : i ∈ I
  · let x := (g i).1
    let y := (g i).2
    obtain ⟨hdiff, hz⟩ := hg i hI
    have hc : ((x i).val : ZMod Q) ≠ ((y i).val : ZMod Q) := by
      intro h
      have hh := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ((x i).isLt.trans_le hl),
        Nat.mod_eq_of_lt ((y i).isLt.trans_le hl)] at hh
      exact hdiff (Fin.ext hh)
    have hdn : (d : ZMod Q) ≠ 0 :=
      fun h => (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d Q).mp h)).not_gt hd'
    have hzero : (∑ j, (d : ZMod Q) * ((x j).val - ((y j).val : ZMod Q)) *
        (v j - w j)) = 0 := by
      simp only [triangular, ite_eq_left hI, form] at eq
      simp only [mul_sub, sum_sub_distrib, x, y] at *
      exact sub_eq_zero.mpr eq
    rw [sum_eq_single i] at hzero
    · exact (mul_ne_zero (mul_ne_zero hdn (sub_ne_zero.mpr hc)) (sub_ne_zero.mpr hi)) hzero
    · intro j _ hji
      rcases lt_or_gt_of_ne hji with hj|hj
      · have hv : v j = w j := by
          by_contra hv
          exact (s.min'_le j (mem_filter.mpr ⟨mem_univ _, hv⟩)).not_gt hj
        rw [hv, sub_self, mul_zero]
      · have heq : x j = y j := hz j hj
        rw [heq, sub_self, mul_zero, zero_mul]
    · simp
  · exact hi (by simpa only [triangular, ite_eq_right hI] using eq)

/-- For prescribed distinct pivots and prescribed modes, each small-divisor
condition saves a factor B/4 in the count of points. -/
lemma family_bound [Fact Q.Prime] (hb : 0 < B) (hq : B ≤ Q) {d : ℕ} (hd : 0 < d)
    (hd' : d < Q) (hl : L ≤ Q) {I : Finset (Fin D)} {g : Rows D L}
    (hg : ∀ i ∈ I, pivot i (g i).1 (g i).2) :
    (univ.filter fun v : Point D Q =>
      ∀ i ∈ I, form d (g i).1 (g i).2 v ∈ nearZero B Q).card * B ^ I.card ≤
        4 ^ I.card * Q ^ D := by
  let choices (i : Fin D) : Finset (ZMod Q) := if i ∈ I then nearZero B Q else univ
  have hc : (univ.filter fun v : Point D Q =>
      ∀ i ∈ I, form d (g i).1 (g i).2 v ∈ nearZero B Q).card ≤
      (Fintype.piFinset choices).card := by
    refine card_le_card_of_injOn (triangular d I g) ?_ (triangular_injective hd hd' hl hg).injOn
    intro v hv
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i ∈ I
    · simpa only [triangular, choices, ite_eq_left hi] using (mem_filter.mp hv).2 i hi
    · simp [choices, hi]
  have cp : (Fintype.piFinset choices).card = (nearZero B Q).card ^ I.card * Q ^ (D - I.card) := by
    rw [Fintype.card_piFinset]
    have cc : ∀ i, (choices i).card = if i ∈ I then (nearZero B Q).card else Q := by
      intro i
      by_cases hi : i ∈ I <;> simp [choices, hi, ZMod.card]
    simp only [cc]
    rw [prod_ite (fun _ => (nearZero B Q).card) (fun _ => Q),
      filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff, prod_const, prod_const,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  rw [cp] at hc
  have hD : I.card ≤ D := by simpa using card_le_univ I
  calc
    _ ≤ (nearZero B Q).card ^ I.card * Q ^ (D - I.card) * B ^ I.card :=
      Nat.mul_le_mul_right _ hc
    _ = ((nearZero B Q).card * B) ^ I.card * Q ^ (D - I.card) := by rw [mul_pow]; ring
    _ ≤ (4 * Q) ^ I.card * Q ^ (D - I.card) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (nearZero_bound hb hq) _)
    _ = _ := by rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hD]

def bad [NeZero Q] (L B d : ℕ) (v : Point D Q) (i : Fin D) : Prop :=
  ∃ x y : Mode D L, pivot i x y ∧ form d x y v ∈ nearZero B Q

end SchurHybrid

namespace SchurHybrid
open Finset
open scoped ComplexConjugate
noncomputable def wave (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

lemma wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp only [wave, mul_add, Complex.ofReal_add, Complex.exp_add]

lemma wave_neg (x : ℝ) : wave (-x) = conj (wave x) := by
  unfold wave
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, Complex.ofReal_neg, neg_mul]

lemma wave_nat (n : ℕ) (x : ℝ) : wave (n * x) = wave x ^ n := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma wave_int (a : ℤ) : wave a = 1 := by
  unfold wave
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

lemma wave_period (x : ℝ) (a : ℤ) : wave (x + a) = wave x := by
  rw [wave_add, wave_int, mul_one]

lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  unfold wave
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma wave_large {x d : ℝ} (hd : 0 ≤ d) (hl : d ≤ x) (hu : x ≤ 1 - d) :
    4 * d ≤ ‖wave x - 1‖ := by
  unfold wave
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  suffices hh : 2 * d ≤ Real.sin (Real.pi * x) by
    exact le_trans (by linarith : 4 * d ≤ 2 * Real.sin (Real.pi * x)) (le_abs_self _)
  have hp := Real.pi_pos
  have aux : ∀ y : ℝ, d ≤ y → y ≤ 1 / 2 → 2 * d ≤ Real.sin (Real.pi * y) := by
    intro y hy ht
    have hl' : 0 ≤ y := hd.trans hy
    refine le_trans ?_ (Real.mul_le_sin (x := Real.pi * y)
      (by positivity) (by nlinarith))
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
    linarith
  by_cases h : x ≤ 1/2
  · exact aux x hl h
  · rw [← Real.sin_pi_sub, show Real.pi - Real.pi * x = Real.pi * (1 - x) by ring]
    exact aux _ (by linarith) (by linarith)

noncomputable def kernel (L : ℕ) (x : ℝ) : ℂ := ∑ i ∈ range L, wave (i * x)

lemma kernel_mul (L : ℕ) (x : ℝ) :
    kernel L x * (wave x - 1) = wave (L * x) - 1 := by
  simp only [kernel, wave_nat, geom_sum_mul]

variable {B Q D L m : ℕ}

lemma kernel_gap (t : ℕ) {x b : ℝ} (hb : 0 < b) (h : 2 ≤ ‖wave x - 1‖ * b) :
    ‖kernel t x‖ ≤ b := by
  have he : ‖kernel t x‖ * ‖wave x - 1‖ ≤ 2 := by
    rw [← norm_mul, kernel_mul]
    exact (norm_sub_le _ _).trans (by rw [wave_norm, norm_one]; norm_num)
  exact le_of_mul_le_mul_right (he.trans (by rwa [mul_comm b]))
    (pos_of_mul_pos_left (by linarith : 0 < ‖wave x - 1‖ * b) hb.le)

def middle (x : ℝ) : Prop := 1/3 < Int.fract x ∧ Int.fract x < 2/3

lemma kernel_miss (L : ℕ) {x : ℝ} (h : ¬ middle x) :
    ‖kernel L (x + 1/2)‖ ≤ 3 := by
  have hf := Int.fract_add_floor x
  have h₀ := Int.fract_nonneg x
  have h₁ := Int.fract_lt_one x
  obtain ⟨y,hy,hy',hw⟩ : ∃ y : ℝ, 1/6 ≤ y ∧ y ≤ 1 - 1/6 ∧ wave (x+1/2) = wave y := by
    by_cases hl : 1/3 < Int.fract x
    · have hh : 2/3 ≤ Int.fract x := le_of_not_gt fun hu => h ⟨hl,hu⟩
      refine ⟨Int.fract x - 1/2, by linarith, by linarith, ?_⟩
      rw [← wave_period (Int.fract x - 1/2) (⌊x⌋+1)]
      push_cast
      congr 1
      linarith
    · refine ⟨Int.fract x + 1/2, by linarith, by linarith, ?_⟩
      rw [← wave_period (Int.fract x + 1/2) ⌊x⌋]
      congr 1
      linarith
  apply kernel_gap L (by norm_num)
  rw [hw]
  linarith [wave_large (by norm_num) hy hy']

/-- Coordinates in the circle are rational with prime denominator Q. -/
noncomputable def angles (v : Point D Q) (j : Fin D) : ℝ :=
  ((v j).val : ℝ) / Q

noncomputable def phase (θ : Fin D → ℝ) (x : Mode D L) (n : ℕ) : ℝ :=
  ∑ j, ((x j).val : ℝ) * (n * θ j + 1/2)

noncomputable def slope (θ : Fin D → ℝ) (d : ℕ) (x y : Mode D L) : ℝ :=
  ∑ j, (d : ℝ) * ((x j).val - ((y j).val : ℝ)) * θ j

lemma wave_slope [NeZero Q] (v : Point D Q) (d : ℕ) (x y : Mode D L) :
    wave (slope (angles v) d x y) = wave ((form d x y v).val / (Q : ℝ)) := by
  let z : ℤ := ∑ j, (d : ℤ) * ((x j).val - ((y j).val : ℤ)) * (v j).val
  have ha : slope (angles v) d x y = (z : ℝ) / Q := by
    unfold slope angles z
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
  have hb : ((form d x y v).val : ZMod Q) = (z : ZMod Q) := by
    unfold z
    push_cast
    simp only [ZMod.natCast_zmod_val, form]
  have hc : (((form d x y v).val : ℤ) : ZMod Q) = (z : ZMod Q) := by exact_mod_cast hb
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hc
  have hkr : (z : ℝ) - (form d x y v).val = (Q : ℝ) * k := by exact_mod_cast hk
  have hq : (Q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Q
  rw [ha, ← wave_period ((form d x y v).val / (Q : ℝ)) k]
  congr 1
  field_simp
  linarith

lemma kernel_separated [NeZero Q] (v : Point D Q) (d : ℕ) (x y : Mode D L)
    (hb : 0 < B) (h : form d x y v ∉ nearZero B Q) (t : ℕ) :
    ‖kernel t (slope (angles v) d x y)‖ ≤ B := by
  have hB : 0 < (B : ℝ) := by positivity
  have hQ : 0 < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  let z := form d x y v
  have hn : Q ≤ z.val * B ∧ Q ≤ (Q - z.val) * B := by
    simpa [nearZero, z] using h
  have hz : (Q : ℝ) ≤ z.val * (B : ℝ) := by exact_mod_cast hn.1
  have hz' : (Q : ℝ) ≤ (Q - (z.val : ℝ)) * B := by
    rw [← Nat.cast_sub (ZMod.val_lt z).le]
    exact_mod_cast hn.2
  have hl : 1 / (B : ℝ) ≤ (z.val : ℝ) / Q := by
    rw [div_le_div_iff₀ hB hQ, one_mul]
    exact hz
  have hu : (z.val : ℝ) / Q ≤ 1 - 1 / (B : ℝ) := by
    field_simp
    linarith
  apply kernel_gap t hB
  rw [wave_slope]
  have hw := (div_le_iff₀ hB).mp (show 4 / (B : ℝ) ≤ ‖wave ((z.val : ℝ) / Q) - 1‖ by
    simpa only [mul_one_div] using wave_large (by positivity) hl hu)
  exact le_trans (by norm_num) hw

lemma cross_sum (θ : Fin D → ℝ) (x y : Mode D L) (a d t : ℕ) :
    (∑ i ∈ range t, wave (phase θ x (a+i*d)) * conj (wave (phase θ y (a+i*d)))) =
    wave (phase θ x a - phase θ y a) * kernel t (slope θ d x y) := by
  rw [kernel, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← wave_neg, ← wave_add, ← wave_add]
  congr 1
  unfold phase slope
  rw [← sub_eq_add_neg, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

end SchurHybrid

namespace SchurHybrid
open Finset
open scoped ComplexConjugate

variable {B Q D L m : ℕ}

def box (L : ℕ) [NeZero L] (I : Finset (Fin D)) : Finset (Mode D L) :=
  univ.filter fun x => ∀ j ∈ I, x j = 0

lemma separated [NeZero L] [NeZero Q] {d : ℕ} {v : Point D Q} {I : Finset (Fin D)}
    (hi : ∀ i, i ∉ I → ¬ bad L B d v i) {x y : Mode D L}
    (hx : x ∈ box L I) (hy : y ∈ box L I) (hxy : x ≠ y) :
    form d x y v ∉ nearZero B Q := by
  let s := univ.filter fun i => x i ≠ y i
  have hn : s.Nonempty := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp hxy
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  let i := s.max' hn
  have hne : x i ≠ y i := (mem_filter.mp (s.max'_mem hn)).2
  have hni : i ∉ I := fun h =>
    hne (((mem_filter.mp hx).2 i h).trans ((mem_filter.mp hy).2 i h).symm)
  have hp : pivot i x y := by
    refine ⟨hne, fun j hj => ?_⟩
    by_contra he
    exact (s.le_max' j (mem_filter.mpr ⟨mem_univ _, he⟩)).not_gt hj
  exact fun h => hi i hni ⟨x, y, hp, h⟩

noncomputable def amplitude (θ : Fin D → ℝ) (X : Finset (Mode D L)) (n : ℕ) : ℂ :=
  ∑ x ∈ X, wave (phase θ x n)

noncomputable def energy (θ : Fin D → ℝ) (X : Finset (Mode D L)) (a d t : ℕ) : ℝ :=
  ∑ i ∈ range t, ‖amplitude θ X (a + i*d)‖ ^ 2

lemma expand_energy (θ : Fin D → ℝ) (X : Finset (Mode D L)) (a d t : ℕ) :
    (energy θ X a d t : ℂ) =
    ∑ x ∈ X, ∑ y ∈ X, ∑ i ∈ range t,
      wave (phase θ x (a+i*d)) * conj (wave (phase θ y (a+i*d))) := by
  unfold energy
  simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, amplitude, map_sum,
    sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

/-- Approximate orthogonality also holds on each frequency slice. -/
lemma energy_error [NeZero L] [NeZero Q] {d : ℕ} {v : Point D Q} {I : Finset (Fin D)}
    (hi : ∀ i, i ∉ I → ¬ bad L B d v i) (hb : 0 < B) {X : Finset (Mode D L)}
    (hx : X ⊆ box L I) (a t : ℕ) :
    |energy (angles v) X a d t - X.card * (t : ℝ)| ≤ X.card * (X.card * (B : ℝ)) := by
  let θ := angles v
  let f (x y : Mode D L) := ∑ i ∈ range t,
    wave (phase θ x (a+i*d)) * conj (wave (phase θ y (a+i*d)))
  have he (x : Mode D L) : f x x = t := by
    unfold f
    simp only [Complex.mul_conj, ← Complex.sq_norm, wave_norm, one_pow, Complex.ofReal_one,
      sum_const, card_range, nsmul_eq_mul, mul_one]
  have hdiag : (X.card : ℂ) * t = ∑ x ∈ X, ∑ y ∈ X, if x = y then (t : ℂ) else 0 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro x h
    rw [sum_ite_eq_of_mem X x _ h]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_natCast, expand_energy, hdiag, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hxx => ?_
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hyy => ?_
  change ‖f x y - (if x = y then (t : ℂ) else 0)‖ ≤ (B : ℝ)
  by_cases h : x = y
  · subst y
    simp [he]
  · rw [ite_eq_right h, sub_zero]
    unfold f
    rw [cross_sum, norm_mul, wave_norm, one_mul]
    exact kernel_separated v d x y hb (separated hi (hx hxx) (hx hyy) h) t

lemma energy_bounds [NeZero L] [NeZero Q] {d t : ℕ} {v : Point D Q} {I : Finset (Fin D)}
    (hi : ∀ i, i ∉ I → ¬ bad L B d v i) (hb : 0 < B) {X : Finset (Mode D L)}
    (hx : X ⊆ box L I) (a : ℕ) (ht : 2 * L ^ D * B ≤ t) :
    (X.card : ℝ) * t ≤ 2 * energy (angles v) X a d t ∧
    energy (angles v) X a d t ≤ 2 * (X.card : ℝ) * t := by
  have hc : X.card ≤ L ^ D := by
    simpa only [Mode, Fintype.card_fun, Fintype.card_fin] using card_le_univ X
  have he : 2 * X.card * B ≤ t := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hc)).trans ht
  have hr : 2 * (X.card : ℝ) * (B : ℝ) ≤ t := by exact_mod_cast he
  have hh := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) X.card)
  obtain ⟨lo,up⟩ := abs_le.mp (energy_error hi hb hx a t)
  constructor <;> nlinarith

end SchurHybrid

namespace SchurHybrid
open Finset
open scoped ComplexConjugate

variable {B Q D L m : ℕ}

lemma slice_sum [NeZero L] {A : Type} [AddCommMonoid A]
    {I : Finset (Fin D)} {j : Fin D} (hj : j ∉ I) (f : Mode D L → A) :
    ∑ x ∈ box L I, f x = ∑ x ∈ box L (insert j I), ∑ r : Fin L, f (Function.update x j r) := by
  rw [← sum_product']
  refine sum_bij' (fun x _ => (Function.update x j 0, x j))
    (fun p _ => Function.update p.1 j p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩, mem_univ _⟩
    by_cases h : i = j
    · simp [h]
    · change Function.update x j 0 i = 0
      rw [Function.update_of_ne h]
      exact (mem_filter.mp hx).2 i ((mem_insert.mp hi).resolve_left h)
  · rintro ⟨x,r⟩ hx
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    have hij : i ≠ j := by rintro rfl; exact hj hi
    rw [Function.update_of_ne hij]
    exact (mem_filter.mp (mem_product.mp hx).1).2 i (mem_insert_of_mem hi)
  · intro x _
    simp [Function.update_idem]
  · rintro ⟨x,r⟩ hx
    have h : x j = 0 := (mem_filter.mp (mem_product.mp hx).1).2 j (mem_insert_self _ _)
    change (Function.update (Function.update x j r) j 0, Function.update x j r j) = (x,r)
    rw [Function.update_self, Function.update_idem, ← h, Function.update_eq_self]
  · intro x _
    simp [Function.update_idem]

lemma slice_card (L : ℕ) [NeZero L] {I : Finset (Fin D)} {j : Fin D} (hj : j ∉ I) :
    (box L I).card = (box L (insert j I)).card * L := by
  simpa using slice_sum hj (fun _ : Mode D L => (1 : ℕ))

lemma phase_update [NeZero L] (θ : Fin D → ℝ) {x : Mode D L} {j : Fin D} (hx : x j = 0)
    (r : Fin L) (n : ℕ) :
    phase θ (Function.update x j r) n =
      phase θ x n + r.val * (n * θ j + 1/2) := by
  have he : r.val * (n * θ j + 1/2) =
      ∑ i : Fin D, if j = i then (r.val : ℝ) * (n * θ j + 1/2) else 0 := by simp
  unfold phase
  rw [he, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i = j
  · subst i; simp [hx]
  · rw [Function.update_of_ne h, ite_eq_right (Ne.symm h), add_zero]

lemma amplitude_slice [NeZero L] (θ : Fin D → ℝ) {I : Finset (Fin D)} {j : Fin D}
    (hj : j ∉ I) (n : ℕ) :
    amplitude θ (box L I) n =
      amplitude θ (box L (insert j I)) n * kernel L (n * θ j + 1/2) := by
  unfold amplitude
  rw [slice_sum hj, sum_mul]
  refine sum_congr rfl fun x hx => ?_
  have h : x j = 0 := (mem_filter.mp hx).2 j (mem_insert_self _ _)
  rw [kernel, ← Fin.sum_univ_eq_sum_range (fun i => wave (i * (n * θ j + 1/2))), mul_sum]
  exact sum_congr rfl fun r _ => by rw [phase_update θ h, wave_add]

end SchurHybrid

namespace SchurHybrid
open Finset
open scoped ComplexConjugate

variable {B Q D L m : ℕ}

def red (θ : Fin D → ℝ) (m n : ℕ) : Prop :=
  ∃ I : Finset (Fin D), I.card ≤ m ∧ ∀ j, j ∉ I → middle (n * θ j)

lemma middle_free {x y : ℝ} (hx : middle x) (hy : middle y) (hz : middle (x+y)) : False := by
  unfold middle at hx hy hz
  have ha := Int.fract_add_floor x
  have hb := Int.fract_add_floor y
  have hc := Int.fract_add_floor (x+y)
  have he : (0 : ℝ) < (⌊x+y⌋ : ℝ) - ⌊x⌋ - ⌊y⌋ ∧
      (⌊x+y⌋ : ℝ) - ⌊x⌋ - ⌊y⌋ < 1 := by constructor <;> linarith
  have hi : 0 < ⌊x+y⌋ - ⌊x⌋ - ⌊y⌋ ∧ ⌊x+y⌋ - ⌊x⌋ - ⌊y⌋ < 1 := by exact_mod_cast he
  omega

lemma sum_free {θ : Fin D → ℝ} (hd : 3*m < D) {x y : ℕ}
    (hx : red θ m x) (hy : red θ m y) (hz : red θ m (x+y)) : False := by
  obtain ⟨I,hI,hi⟩ := hx
  obtain ⟨J,hJ,hj⟩ := hy
  obtain ⟨K,hK,hk⟩ := hz
  have hu : (I ∪ J ∪ K).card < (univ : Finset (Fin D)).card := by
    rw [card_univ, Fintype.card_fin]
    have := card_union_le I J
    have := card_union_le (I ∪ J) K
    omega
  obtain ⟨i,_,h⟩ := exists_mem_notMem_of_card_lt_card hu
  simp only [mem_union, not_or] at h
  have he := hk i h.2
  rw [Nat.cast_add, add_mul] at he
  exact middle_free (hi i h.1.1) (hj i h.1.2) he

end SchurHybrid
