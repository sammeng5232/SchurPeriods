import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Elementary upper bounds for the interval and cyclic problems. -/
namespace Hybrid
open Finset

/-- Colors are predicates on the nonnegative integers. For a periodic
    coloring the value at zero is the color of the zero residue. -/
def Period (t q : ℕ) : Prop :=
  2 ≤ q ∧ ∃ R : ℕ → Prop,
    (∀ x, R (x + q) ↔ R x) ∧
    (∀ x y, R x → R y → ¬ R (x + y)) ∧
    ∀ a d : ℕ, 0 < d → d < q → ∃ i < t, R (a + i * d)

/-- An admissible coloring of the positive interval [1,N]. The two red
    summands may agree, and a progression has strictly positive step. -/
def Admits (t N : ℕ) : Prop :=
  ∃ R : ℕ → Prop,
    (∀ x y, 0 < x → 0 < y → x + y ≤ N → R x → R y → ¬ R (x + y)) ∧
    ∀ a d : ℕ, 0 < a → 0 < d → a + (t-1) * d ≤ N → ∃ i < t, R (a + i * d)

theorem from_period {t q : ℕ} (h : Period t q) :
    Admits t (q * (t-1)) := by
  obtain ⟨_, R, _, hf, hh⟩ := h
  refine ⟨R, fun x y _ _ _ => hf x y, ?_⟩
  intro a d ha hd he
  apply hh a d hd
  by_contra! hq
  have hle := Nat.mul_le_mul_left (t-1) hq
  rw [mul_comm (t-1) q] at hle
  omega

/-- The neighborhood recurrence with b possible labels per color. -/
def cap (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 1 + (n+1) * b * cap b n

/-- All pairs are covered. Two edges of the same color and label from
    the least vertex exclude that color between their endpoints. -/
private lemma cover_bound {b : ℕ} (E : ℕ → Fin b → ℕ → ℕ → Prop)
    (C V : Finset ℕ)
    (cover : ∀ x ∈ V, ∀ y ∈ V, x < y → ∃ k ∈ C, ∃ s, E k s x y)
    (rule : ∀ k ∈ C, ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x < y → y < z →
      ∀ s u, E k s x y → E k s x z → ¬ E k u y z) :
    V.card ≤ cap b C.card := by
  classical
  induction C using Finset.strongInductionOn generalizing V with
  | _ C ih =>
    rcases V.eq_empty_or_nonempty with hv | hv
    · simp [hv]
    let a := V.min' hv
    have ha : a ∈ V := min'_mem V hv
    have low (x : ℕ) (hx : x ∈ V.erase a) : a < x :=
      lt_of_le_of_ne (min'_le V x (mem_erase.mp hx).2) (Ne.symm (mem_erase.mp hx).1)
    by_cases hc : C = ∅
    · have h : V.erase a = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨k,hk,_⟩ := cover a ha x (mem_erase.mp hx).2 (low x hx)
        simp [hc] at hk
      have he := insert_erase ha
      rw [h] at he
      rw [← he,hc]
      simp [cap]
    let W := fun p : ℕ × Fin b => (V.erase a).filter fun x => E p.1 p.2 a x
    let P := C ×ˢ (univ : Finset (Fin b))
    have hcov : V.erase a ⊆ P.biUnion W := by
      intro x hx
      obtain ⟨k,hk,s,h⟩ := cover a ha x (mem_erase.mp hx).2 (low x hx)
      exact mem_biUnion.mpr ⟨(k,s),mem_product.mpr ⟨hk, mem_univ _⟩,mem_filter.mpr ⟨hx,h⟩⟩
    have hw : ∀ p ∈ P, (W p).card ≤ cap b (C.card-1) := by
      rintro ⟨k,s⟩ hks
      have hk := (mem_product.mp hks).1
      change k ∈ C at hk
      have sub : W (k,s) ⊆ V := (filter_subset _ _).trans (erase_subset _ _)
      rw [← card_erase_of_mem hk]
      apply ih (C.erase k) (erase_ssubset hk)
      · intro y hy z hz hyz
        obtain ⟨l,hl,u,hu⟩ := cover y (sub hy) z (sub hz) hyz
        refine ⟨l, mem_erase.mpr ⟨?_,hl⟩, u, hu⟩
        intro he
        subst l
        exact rule k hk a ha y (sub hy) z (sub hz) (low y (mem_filter.mp hy).1)
          hyz s u (mem_filter.mp hy).2 (mem_filter.mp hz).2 hu
      · intro l hl x hx y hy z hz
        exact rule l (mem_erase.mp hl).2 x (sub hx) y (sub hy) z (sub hz)
    have hb : (V.erase a).card ≤ C.card * b * cap b (C.card-1) := by
      refine (card_le_card hcov).trans ((card_biUnion_le).trans ((sum_le_sum hw).trans ?_))
      simp [P]
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hc)
    have hvpos := card_pos.mpr hv
    have hstep : cap b C.card = 1 + C.card * b * cap b (C.card-1) := by
      conv => lhs; rw [← Nat.sub_add_cancel hpos, cap]
      rw [Nat.sub_add_cancel hpos]
    rw [hstep]
    rw [card_erase_of_mem ha] at hb
    omega

private lemma cap_two (r : ℕ) :
    cap 2 r + 1 ≤ 2^(r+1) * r.factorial := by
  induction r with
  | zero => simp [cap]
  | succ r ih =>
    have h := Nat.mul_le_mul_left (2 * (r+1)) ih
    rw [cap, Nat.factorial_succ, pow_succ 2 (r+1)]
    nlinarith

private lemma cap_one (r : ℕ) (hr : 1 ≤ r) :
    cap 1 r + 1 ≤ 3 * r.factorial := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r = 0
    · simp [h,cap]
    have hh := Nat.mul_le_mul_left (r+1) (ih (by omega))
    rw [cap,Nat.factorial_succ]
    nlinarith [show 1 ≤ r by omega]

/-- Color a difference d by a red multiple in d,2d,...,td. -/
theorem interval_bound {t N : ℕ} (ht : 2 ≤ t) (h : Admits t N) :
    N < t * (3 * t.factorial) := by
  obtain ⟨R,hf,hh⟩ := h
  by_contra! hn
  let V := range (3 * t.factorial)
  let C := Icc 1 t
  let E := fun (k : ℕ) (_ : Fin 1) (x y : ℕ) => R (k * (y-x))
  have bound (x y : ℕ) (hy : y ∈ V) : t * (y-x) ≤ N :=
    (Nat.mul_le_mul_left t (le_trans (Nat.sub_le _ _) (mem_range.mp hy).le)).trans hn
  have hv : V.card ≤ cap 1 C.card := by
    refine cover_bound E C V ?_ ?_
    · intro x _ y hy hxy
      have hp : 0 < y-x := by omega
      have he : y-x + (t-1)*(y-x) = t*(y-x) := by
        rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ t)]
      obtain ⟨i,hi,hr⟩ := hh _ _ hp hp (he.le.trans (bound x y hy))
      refine ⟨i+1,mem_Icc.mpr ⟨by omega, by omega⟩,0,?_⟩
      simpa [E,Nat.succ_mul,add_comm] using hr
    · intro k hk x _ y _ z hz hxy hyz s u ha hb hc
      obtain ⟨hk1,hkt⟩ := mem_Icc.mp hk
      have he : k*(y-x) + k*(z-y) = k*(z-x) := by
        rw [← mul_add, show y-x+(z-y)=z-x by omega]
      have hn' := (Nat.mul_le_mul_right (z-x) hkt).trans (bound x z hz)
      have hh' : k*(y-x)+k*(z-y) ≤ N := he.le.trans hn'
      exact hf _ _ (Nat.mul_pos hk1 (by omega)) (Nat.mul_pos hk1 (by omega))
        hh' ha hc (by rw [he]; exact hb)
  have hc : C.card = t := by simp [C, Nat.card_Icc]
  rw [hc, show V.card = 3 * t.factorial by simp [V]] at hv
  have := cap_one t (by omega)
  omega

private lemma shift {q : ℕ} {R : ℕ → Prop} (hp : ∀ x, R (x+q) ↔ R x) (x k : ℕ) :
    R (x+k*q) ↔ R x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← add_assoc, hp, ih]

private lemma no_gap {q : ℕ} {R : ℕ → Prop} (hp : ∀ x, R (x+q) ↔ R x)
    (hf : ∀ x y, R x → R y → ¬ R (x+y))
    {x k b : ℕ} (hb : b ≤ q) (ha : R (k*x)) (hc : R (k*(x+b))) :
    ¬ R (k*b) ∧ ¬ R (k*(q-b)) := by
  constructor
  · exact fun h => hf _ _ ha h (by rw [← mul_add]; exact hc)
  · intro h
    apply hf _ _ hc h
    rw [← mul_add, add_assoc, Nat.add_sub_of_le hb, mul_add, shift hp]
    exact ha

/-- A centered progression needs only floor(t/2) absolute multipliers.
    Its sign is a label, discarded together with its opposite. -/
theorem period_bound {t q : ℕ} (h : Period t q) :
    q < 2^(t/2+1) * (t/2).factorial := by
  obtain ⟨_,R,hp,hf,hh⟩ := h
  let r := t/2
  let C := Icc 1 r
  let E := fun (k : ℕ) (s : Fin 2) (x y : ℕ) =>
    if s = 0 then R (k*(y-x)) else R (k*(q-(y-x)))
  have h0 : ¬ R 0 := fun h => hf 0 0 h h h
  have hcov : q ≤ cap 2 r := by
    have bound : (range q).card ≤ cap 2 C.card := by
      refine cover_bound E C (range q) ?_ ?_
      · intro x _ y hy hxy
        let d := y-x
        have hd : 0 < d := by unfold d; omega
        have hdq : d < q := lt_of_le_of_lt (Nat.sub_le _ _) (mem_range.mp hy)
        obtain ⟨i,hi,hiR⟩ := hh (r*(q-d)) d hd hdq
        have hrad : i ≤ 2*r := by unfold r; omega
        by_cases h : i ≤ r
        · have he : r*(q-d)+i*d = (r-i)*(q-d)+i*q := by
            calc
              _ = ((r-i)+i)*(q-d)+i*d := by rw [Nat.sub_add_cancel h]
              _ = _ := by rw [add_mul,add_assoc,← mul_add, Nat.sub_add_cancel hdq.le]
          rw [he,shift hp] at hiR
          have hne : i ≠ r := by
            intro hi'
            rw [hi', Nat.sub_self, zero_mul] at hiR
            exact h0 hiR
          exact ⟨r-i,mem_Icc.mpr ⟨by omega,by omega⟩,1,by simpa [E,d] using hiR⟩
        · have he : r*(q-d)+i*d = (i-r)*d+r*q := by
            calc
              _ = r*(q-d)+((i-r)+r)*d := by rw [Nat.sub_add_cancel (by omega : r ≤ i)]
              _ = _ := by
                rw [add_mul,add_left_comm,← mul_add,Nat.sub_add_cancel hdq.le]
          rw [he,shift hp] at hiR
          exact ⟨i-r,mem_Icc.mpr ⟨by omega,by omega⟩,0,by simpa [E,d] using hiR⟩
      · intro k _ x _ y _ z hz hxy hyz s u ha hc
        have hzq := mem_range.mp hz
        have hb : y-x+(z-y)=z-x := by omega
        have hd : q-(z-x)+(z-y)=q-(y-x) := by omega
        have hn : ¬ R (k*(z-y)) ∧ ¬ R (k*(q-(z-y))) := by
          by_cases hs : s = 0
          · simp only [E,hs,↓reduceIte] at ha hc
            exact no_gap hp hf (by omega) ha (by rw [hb]; exact hc)
          · simp only [E,hs,↓reduceIte] at ha hc
            exact no_gap hp hf (by omega) hc (by rw [hd]; exact ha)
        unfold E
        split
        · exact hn.1
        · exact hn.2
    simpa [C,Nat.card_Icc] using bound
  exact lt_of_le_of_lt hcov (lt_of_lt_of_le (Nat.lt_succ_self _) (cap_two r))

end Hybrid
