import Lower

/-! Bounds for the two extremal functions. All divisions and logarithms here
    are natural-number operations. No analytic limits are needed. -/
namespace Hybrid
open scoped Classical

/-- The largest admissible modulus. The search cap is proved in Upper.lean. -/
noncomputable def M (t : ℕ) : ℕ :=
  Nat.findGreatest (Period t) (2^(t/2+1) * (t/2).factorial)

/-- The least interval length forcing a red Schur triple or a blue t-term
    arithmetic progression. The default is never used when t ≥ 2. -/
noncomputable def SW (t : ℕ) : ℕ :=
  if h : ∃ N, ¬ Admits t N then Nat.find h else 0

variable {t q N n : ℕ}

private lemma binary (ht : 2 ≤ t) : Period t 2 := by
  refine ⟨le_rfl, fun x => x % 2 = 1, fun x => by omega, fun x y => by omega, ?_⟩
  intro a d hd he
  by_cases ha : a % 2 = 1
  · exact ⟨0,by omega,by simpa using ha⟩
  · refine ⟨1,by omega,?_⟩
    simp only [one_mul]
    omega

theorem largest_period (ht : 2 ≤ t) :
    Period t (M t) ∧ ∀ q, Period t q → q ≤ M t := by
  have h := binary ht
  exact ⟨Nat.findGreatest_spec (period_bound h).le h,
    fun _ hq => Nat.le_findGreatest (period_bound hq).le hq⟩

theorem SW_spec (ht : 2 ≤ t) :
    ¬ Admits t (SW t) ∧ ∀ N < SW t, Admits t N := by
  have h : ∃ N, ¬ Admits t N :=
    ⟨_, fun ha => (lt_irrefl _) (interval_bound ht ha)⟩
  rw [SW, dite_eq_left h]
  exact ⟨Nat.find_spec h, fun N hn => Classical.byContradiction (Nat.find_min h hn)⟩

theorem below_SW (ht : 2 ≤ t) (h : Admits t N) : N < SW t := by
  by_contra! he
  apply (SW_spec ht).1
  obtain ⟨R,hf,hh⟩ := h
  exact ⟨R, fun x y hx hy hxy => hf x y hx hy (hxy.trans he),
    fun a d ha hd had => hh a d ha hd (had.trans he)⟩

theorem factorial_bounds (ht : 2 ≤ t) :
    M t < 2^(t/2+1) * (t/2).factorial ∧
    M t * (t-1) < SW t ∧ SW t ≤ t * (3 * t.factorial) := by
  have hp := (largest_period ht).1
  refine ⟨period_bound hp, below_SW ht (from_period hp), ?_⟩
  by_contra! h
  exact (lt_irrefl _) (interval_bound ht ((SW_spec ht).2 _ h))

/-- An explicit lower bound valid across the entire range t ≥ 2^768. -/
theorem modulus_lower (hn : 3 ≤ n) (ht : 2^(256*n) ≤ t) :
    2^(100*n^2) < M t := by
  obtain ⟨q, hq, hlo, hup⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2^(100*n^2)) (by positivity)
  have ht' : 2 ≤ t := le_trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 1 ≤ 256*n)) ht
  exact hlo.trans_le ((largest_period ht').2 q (SchurHybrid.prime_period hn ht hq hlo hup))

theorem log_squared (ht : 2^768 ≤ t) :
    2^(100*(Nat.log 2 t / 256)^2) < M t := by
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) ht
  refine modulus_lower (by omega) ?_
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 256*(Nat.log 2 t/256) ≤
    Nat.log 2 t)) (Nat.pow_log_le_self 2 (by omega : t ≠ 0))

set_option exponentiation.threshold 1024 in
theorem superpolynomial (k : ℕ) (ht : 2^(256*(6*k+3)) ≤ t) :
    t^k < M t ∧ t^k < SW t := by
  let m := Nat.log 2 t / 256
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) ht
  have hm : 6*k+3 ≤ m := by unfold m; omega
  have h2 : 2^768 ≤ t := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : 768 ≤ 256*(6*k+3))).trans ht
  have ht' : 2 ≤ t := by omega
  have he : (Nat.log 2 t + 1) * k ≤ 100*m^2 := by
    have hl : Nat.log 2 t + 1 ≤ 512*m := by unfold m; omega
    refine (Nat.mul_le_mul_right k hl).trans ?_
    nlinarith [Nat.mul_le_mul_left m hm]
  have hl : t^k < M t := by
    refine lt_of_le_of_lt ?_ (log_squared h2)
    refine (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) t).le k).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) he
  have hw : M t ≤ M t * (t-1) := Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨hl, hl.trans (hw.trans_lt (factorial_bounds ht').2.1)⟩

end Hybrid
