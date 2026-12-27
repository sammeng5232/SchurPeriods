import Torus
import Upper

/- The fixed-cutoff hitting estimate below adapts part of the proof of hit
   by @EugeneDraitsev in Left to Solve PR 348355 (Apache-2.0, see LICENSE).
   Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Changes include the new averaged miss estimate, the count for exactly n
   exceptional coordinates, explicit parameters and a cyclic conclusion. -/

/-!
A quantitative version of the torus construction. Each exceptional set of
n pivots only needs n pairs of modes. We count all misses on the remaining
coordinates, so the frequency box can have constant side length.
-/
namespace SchurHybrid
open Finset
variable {D L B Q n : ℕ}

/-- A union bound scaled by a common denominator. -/
private lemma cost_union {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (b c : ℕ)
    (h : ∀ i ∈ s, (f i).card * b ≤ c) : (s.biUnion f).card * b ≤ s.card * c := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  simpa using sum_le_sum h

open scoped Classical in
private noncomputable def lost (D L B Q n d : ℕ) [NeZero Q] : Finset (Point D Q) :=
  univ.filter fun v => n ≤ (univ.filter (bad L B d v)).card

/- For fixed step d and a prescribed set I of exceptional coordinates. -/
open scoped Classical in
private lemma given_set [Fact Q.Prime] [NeZero L]
    (hb : 0 < B) (hq : B ≤ Q) (hl : L ≤ Q) {d : ℕ} (hd : 0 < d) (hdq : d < Q)
    (I : Finset (Fin D)) :
    (univ.filter fun v : Point D Q => ∀ i ∈ I, bad L B d v i).card * B^I.card ≤
      (L^D * L^D)^I.card * (4^I.card * Q^D) := by
  let J := I → Mode D L × Mode D L
  let extend := fun (g : J) (i : Fin D) =>
    if h : i ∈ I then g ⟨i,h⟩ else ((fun _ => 0),(fun _ => 0))
  let certs := (univ : Finset J).filter fun g =>
    ∀ i ∈ I, pivot i (extend g i).1 (extend g i).2
  let F := fun g : J => univ.filter fun v : Point D Q =>
    ∀ i ∈ I, form d (extend g i).1 (extend g i).2 v ∈ nearZero B Q
  have cover : (univ.filter fun v : Point D Q => ∀ i ∈ I, bad L B d v i) ⊆
      certs.biUnion F := by
    intro v hv
    have hw : ∀ i : I, ∃ x y : Mode D L, pivot i x y ∧ form d x y v ∈ nearZero B Q :=
      fun i => (mem_filter.mp hv).2 i i.property
    choose x y hxy using hw
    let g : J := fun i => (x i,y i)
    refine mem_biUnion.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, ?_⟩,
      mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    · intro i hi
      simpa only [extend,g,dite_eq_left hi] using (hxy ⟨i,hi⟩).1
    · intro i hi
      simpa only [extend,g,dite_eq_left hi] using (hxy ⟨i,hi⟩).2
  have hcard : certs.card ≤ (L^D * L^D)^I.card := by
    simpa [J,Mode,Fintype.card_fun] using card_le_univ certs
  refine (Nat.mul_le_mul_right _ (card_le_card cover)).trans ?_
  refine (cost_union certs F _ (4^I.card * Q^D) ?_).trans (Nat.mul_le_mul_right _ hcard)
  intro g hg
  exact family_bound hb hq hd hdq hl (I := I) (g := extend g) (mem_filter.mp hg).2

open scoped Classical in
private lemma given_step [Fact Q.Prime] [NeZero L] (n D : ℕ)
    (hb : 0 < B) (hq : B ≤ Q) (hl : L ≤ Q) {d : ℕ} (hd : 0 < d) (hdq : d < Q) :
    (lost D L B Q n d).card * B^n ≤ 2^D * ((L^D * L^D)^n * (4^n * Q^D)) := by
  let S := (univ : Finset (Finset (Fin D))).filter fun I => I.card = n
  let F := fun I : Finset (Fin D) => univ.filter fun v : Point D Q => ∀ i ∈ I, bad L B d v i
  have cover : lost D L B Q n d ⊆ S.biUnion F := by
    intro v hv
    obtain ⟨I,hI,hc⟩ := exists_subset_card_eq (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨I,mem_filter.mpr ⟨mem_univ _,hc⟩,
      mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp (hI hi)).2⟩⟩
  have hcard : S.card ≤ 2^D := by simpa using card_le_univ S
  refine (Nat.mul_le_mul_right _ (card_le_card cover)).trans ?_
  refine (cost_union S F _ ((L^D * L^D)^n * (4^n * Q^D)) ?_).trans
    (Nat.mul_le_mul_right _ hcard)
  intro I hI
  have hc : I.card = n := (mem_filter.mp hI).2
  rw [← hc]
  exact given_set hb hq hl hd hdq I

private lemma choose_periodic_point [Fact Q.Prime] [NeZero L]
    (hb : 0 < B) (hq : B ≤ Q) (hl : L ≤ Q)
    (cost : Q * (2^D * ((L^D * L^D)^n * 4^n)) < B^n) :
    ∃ v : Point D Q, ∀ d : ℕ, 0 < d → d < Q → ∃ I : Finset (Fin D),
      I.card < n ∧ ∀ i, i ∉ I → ¬ bad L B d v i := by
  classical
  let S := Ico 1 Q
  let F := fun d => lost D L B Q n d
  have hsize : S.card ≤ Q := by simp [S]
  have hlt : (S.biUnion F).card * B^n < (univ : Finset (Point D Q)).card * B^n := by
    have hcount : (univ : Finset (Point D Q)).card = Q^D := by
      simp [Point,ZMod.card]
    rw [hcount]
    calc
      _ ≤ S.card * (2^D * ((L^D * L^D)^n * (4^n * Q^D))) := by
        apply cost_union
        intro d hd
        exact given_step n D hb hq hl (mem_Ico.mp hd).1 (mem_Ico.mp hd).2
      _ ≤ Q * (2^D * ((L^D * L^D)^n * (4^n * Q^D))) := Nat.mul_le_mul_right _ hsize
      _ = Q * (2^D * ((L^D * L^D)^n * 4^n)) * Q^D := by ring
      _ < B^n * Q^D := Nat.mul_lt_mul_of_pos_right cost (by have := hb.trans_le hq; positivity)
      _ = _ := mul_comm _ _
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_mul_lt_mul_right hlt (Nat.zero_le _))
  refine ⟨v, fun d hd hd' => ⟨univ.filter (bad L B d v), ?_, ?_⟩⟩
  · by_contra! h
    exact hv (mem_biUnion.mpr ⟨d, mem_Ico.mpr ⟨hd,hd'⟩, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  · exact fun i hi h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)

/-- If an integer fails the relaxed red test, at least n of its surviving
    coordinates miss the arc. Each one bounds the very same squared norm. -/
private lemma many_misses [NeZero L] (θ : Fin D → ℝ) {I : Finset (Fin D)}
    (hn : 0 < n) (hI : I.card < n) {x : ℕ} (h : ¬ red θ (2*n-1) x) :
    (n : ℝ) * ‖amplitude θ (box L I) x‖^2 ≤
      ∑ j ∈ Iᶜ, 9 * ‖amplitude θ (box L (insert j I)) x‖^2 := by
  classical
  let M := (Iᶜ : Finset (Fin D)).filter fun j => ¬ middle (x * θ j)
  have hM : n ≤ M.card := by
    by_contra! hlt
    refine h ⟨I ∪ M, ?_, ?_⟩
    · have := card_union_le I M
      omega
    · intro j hj
      by_contra hmiss
      have hji : j ∉ I := fun hi => hj (mem_union_left _ hi)
      exact hj (mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr hji, hmiss⟩))
  let f := fun j => 9 * ‖amplitude θ (box L (insert j I)) x‖^2
  have each : ∀ j ∈ M, ‖amplitude θ (box L I) x‖^2 ≤ f j := by
    intro j hj
    obtain ⟨hs,hm⟩ := mem_filter.mp hj
    unfold f
    rw [amplitude_slice θ (mem_compl.mp hs), norm_mul, mul_pow, mul_comm (9:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hker := kernel_miss L hm
    nlinarith [norm_nonneg (kernel L (x * θ j + 1/2))]
  calc
    _ ≤ (M.card : ℝ) * ‖amplitude θ (box L I) x‖^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (sq_nonneg _)
    _ = ∑ _j ∈ M, ‖amplitude θ (box L I) x‖^2 := by simp
    _ ≤ ∑ j ∈ M, f j := sum_le_sum each
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
      intro i _ _
      unfold f
      positivity)

private lemma missed_progression [NeZero L] (θ : Fin D → ℝ) {I : Finset (Fin D)}
    (hn : 0 < n) (hI : I.card < n) {a d t : ℕ}
    (h : ∀ i < t, ¬ red θ (2*n-1) (a+i*d)) :
    (n : ℝ) * energy θ (box L I) a d t ≤
      ∑ j ∈ Iᶜ, 9 * energy θ (box L (insert j I)) a d t := by
  unfold energy
  simp only [mul_sum]
  rw [sum_comm (s := Iᶜ)]
  exact sum_le_sum fun i hi => many_misses θ hn hI (h i (mem_range.mp hi))

/-- A constant frequency cutoff suffices once n misses are charged. -/
private lemma hit_fixed [NeZero L] [NeZero Q] {d t : ℕ} {v : Point D Q}
    {I : Finset (Fin D)} (hi : ∀ i, i ∉ I → ¬ bad L B d v i)
    (hn : 0 < n) (hI : I.card < n) (hb : 0 < B) (hl : 36 * D < L * n)
    (a : ℕ) (ht : 2 * L^D * B ≤ t) :
    ∃ i < t, red (angles v) (2*n-1) (a+i*d) := by
  by_contra! h
  let θ := angles v
  have hc : 0 < (box L I).card := card_pos.mpr
    ⟨fun _ => 0, mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩⟩
  have ht' : 0 < t := by
    have := Nat.pos_of_ne_zero (NeZero.ne L)
    exact lt_of_lt_of_le (by positivity) ht
  have he := (energy_bounds hi hb (Subset.rfl : box L I ⊆ box L I) a ht).1
  have hs : ∀ j ∈ Iᶜ, (L : ℝ) * (9 * energy θ (box L (insert j I)) a d t) ≤
      18 * ((box L I).card : ℝ) * t := by
    intro j hj
    have hsub : box L (insert j I) ⊆ box L I := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, fun i hi =>
        (mem_filter.mp hx).2 i (mem_insert_of_mem hi)⟩
    have hu := (energy_bounds hi hb hsub a ht).2
    rw [slice_card L (mem_compl.mp hj), Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 9))
      (Nat.cast_nonneg L)).trans_eq (by ring)
  have hbound : (L : ℝ) * (n * energy θ (box L I) a d t) ≤
      D * (18 * ((box L I).card : ℝ) * t) := by
    refine le_trans (mul_le_mul_of_nonneg_left (missed_progression θ hn hI h)
      (Nat.cast_nonneg L)) ?_
    rw [mul_sum]
    refine (sum_le_sum hs).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard : (Iᶜ : Finset (Fin D)).card ≤ D := by simpa using card_le_univ Iᶜ
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have h1 : 36 * (D : ℝ) < L * (n : ℝ) := by exact_mod_cast hl
  have h2 := mul_lt_mul_of_pos_right h1
    (show 0 < ((box L I).card : ℝ) * t by positivity)
  have h3 := mul_le_mul_of_nonneg_left he (show 0 ≤ (L : ℝ) * n by positivity)
  unfold θ at hbound
  linarith only [h2,h3,hbound]

private lemma repeats [NeZero Q] (v : Point D Q) (m x : ℕ) :
    red (angles v) m (x+Q) ↔ red (angles v) m x := by
  have hq : (Q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne Q)
  have step (j : Fin D) : middle (↑(x+Q) * angles v j) ↔ middle (x * angles v j) := by
    have he : (↑(x+Q) : ℝ) * angles v j = x * angles v j + (v j).val := by
      rw [Nat.cast_add, add_mul]
      unfold angles
      field_simp
    rw [he]
    unfold middle
    rw [Int.fract_add_natCast]
  simp only [red,step]

private lemma sufficient [Fact Q.Prime] [NeZero L] {t : ℕ}
    (hn : 0 < n) (hD : 3 * (2*n-1) < D) (hL : 36 * D < L * n)
    (hb : 0 < B) (hq : B ≤ Q) (hl : L ≤ Q)
    (cost : Q * (2^D * ((L^D * L^D)^n * 4^n)) < B^n)
    (ht : 2 * L^D * B ≤ t) : Hybrid.Period t Q := by
  obtain ⟨v,hv⟩ := choose_periodic_point hb hq hl cost
  refine ⟨(Fact.out : Q.Prime).two_le, red (angles v) (2*n-1), repeats v _, ?_, ?_⟩
  · intro x y hx hy
    exact sum_free hD hx hy
  · intro a d hd hdq
    obtain ⟨I,hI,hi⟩ := hv d hd hdq
    exact hit_fixed hi hn hI hb hL a ht

/-- All primes in this dyadic interval work. -/
theorem prime_period {t : ℕ} (hn : 3 ≤ n) (ht : 2^(256*n) ≤ t)
    (hp : Q.Prime) (lo : 2^(100*n^2) < Q) (up : Q ≤ 2 * 2^(100*n^2)) :
    Hybrid.Period t Q := by
  let _ : Fact Q.Prime := ⟨hp⟩
  have he : 207*n ≤ 100*n^2 := by nlinarith
  have hq : 2^(207*n) ≤ Q := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans lo.le
  have hl : 256 ≤ Q := by
    rw [show 256 = 2^8 by decide]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ 207*n)).trans hq
  refine sufficient (B := 2^(207*n)) (L := 256) (D := 6*n) (n := n)
    (by omega) (by omega) (by omega) (by positivity) hq hl ?_ ?_
  · refine lt_of_le_of_lt (Nat.mul_le_mul_right _ up) ?_
    rw [show 256 = 2^8 by decide, show 4 = 2^2 by decide, mul_comm 2 (2^(100*n^2)), ← pow_succ]
    simp only [← pow_mul, ← pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    nlinarith
  · refine le_trans ?_ ht
    rw [show 256 = 2^8 by decide, mul_comm 2 ((2^8)^(6*n)), ← pow_mul, ← pow_succ, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end SchurHybrid
