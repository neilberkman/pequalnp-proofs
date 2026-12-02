import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace PEqualNP.Outside.L_gct_149

lemma digits2_sum_eq (n : ℕ) :
    (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 (n / 2)).sum := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [Nat.digits_def' (by omega : 1 < 2) (Nat.succ_pos k)]
    simp

lemma digits2_succ (m : ℕ) :
    (Nat.digits 2 (m + 1)).sum ≤ (Nat.digits 2 m).sum + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [digits2_sum_eq (m + 1), digits2_sum_eq m]
    by_cases h : m % 2 = 0
    · have h1 : (m + 1) % 2 = 1 := by omega
      have h2 : (m + 1) / 2 = m / 2 := by omega
      rw [h, h1, h2]
      omega
    · have h1 : m % 2 = 1 := by omega
      have h2 : (m + 1) % 2 = 0 := by omega
      have h3 : (m + 1) / 2 = m / 2 + 1 := by omega
      rw [h1, h2, h3]
      have hlt : m / 2 < m := by omega
      have := ih (m / 2) hlt
      omega

lemma digits2_add_le (a b : ℕ) :
    (Nat.digits 2 (a + b)).sum ≤ (Nat.digits 2 a).sum + (Nat.digits 2 b).sum := by
  suffices h : ∀ k a b : ℕ, a + b = k →
      (Nat.digits 2 (a + b)).sum ≤ (Nat.digits 2 a).sum + (Nat.digits 2 b).sum from
    h (a + b) a b rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a b hab
    cases a with
    | zero => simp [Nat.digits]
    | succ a' =>
      cases b with
      | zero => simp [Nat.digits]
      | succ b' =>
        let x := a' + 1
        let y := b' + 1
        change (Nat.digits 2 (x + y)).sum ≤ (Nat.digits 2 x).sum + (Nat.digits 2 y).sum
        rw [digits2_sum_eq (x + y), digits2_sum_eq x, digits2_sum_eq y]
        have hlt : x / 2 + y / 2 < k := by omega
        have hih := ih (x / 2 + y / 2) hlt (x / 2) (y / 2) rfl
        by_cases hxy : x % 2 + y % 2 < 2
        · have hm : (x + y) % 2 = x % 2 + y % 2 := by omega
          have hd : (x + y) / 2 = x / 2 + y / 2 := by omega
          rw [hm, hd]
          omega
        · have hx1 : x % 2 = 1 := by omega
          have hy1 : y % 2 = 1 := by omega
          have hm : (x + y) % 2 = 0 := by omega
          have hd : (x + y) / 2 = x / 2 + y / 2 + 1 := by omega
          rw [hx1, hy1, hm, hd]
          have hsucc := digits2_succ (x / 2 + y / 2)
          omega

lemma digits2_mul_two (m : ℕ) :
    (Nat.digits 2 (m * 2)).sum = (Nat.digits 2 m).sum := by
  rw [digits2_sum_eq (m * 2)]
  have h1 : (m * 2) % 2 = 0 := by omega
  have h2 : (m * 2) / 2 = m := by omega
  rw [h1, h2, zero_add]

lemma digits2_mul_pow_two (m k : ℕ) :
    (Nat.digits 2 (m * 2 ^ k)).sum = (Nat.digits 2 m).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, digits2_mul_two, ih]

lemma digits2_sum_le (m : ℕ) :
    (Nat.digits 2 m).sum ≤ m := by
  induction m with
  | zero => simp [Nat.digits]
  | succ m ih =>
    have h := digits2_succ m
    omega

lemma digits2_finset_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    (Nat.digits 2 (∑ j ∈ s, f j)).sum ≤ ∑ j ∈ s, (Nat.digits 2 (f j)).sum := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.digits]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (digits2_add_le (f a) (∑ j ∈ s, f j)).trans (Nat.add_le_add_left ih _)

end PEqualNP.Outside.L_gct_149

theorem PEqualNP.Outside.L_gct_149 : (∀ (n : ℕ) (α : Fin n → ℕ), (Nat.digits 2 (∑ j, α j * 2 ^ (j : ℕ))).sum ≤ ∑ j, α j ∧ 2 * ∑ j, α j * 2 ^ (j : ℕ) ≤ (∑ j, α j) * 2 ^ n) := by
  intro n α
  constructor
  · calc
      (Nat.digits 2 (∑ j : Fin n, α j * 2 ^ (j : ℕ))).sum
          ≤ ∑ j : Fin n, (Nat.digits 2 (α j * 2 ^ (j : ℕ))).sum :=
            PEqualNP.Outside.L_gct_149.digits2_finset_sum_le Finset.univ (fun j => α j * 2 ^ (j : ℕ))
      _ = ∑ j : Fin n, (Nat.digits 2 (α j)).sum := by
            refine Finset.sum_congr rfl ?_
            intro j _
            exact PEqualNP.Outside.L_gct_149.digits2_mul_pow_two (α j) (j : ℕ)
      _ ≤ ∑ j : Fin n, α j := by
            refine Finset.sum_le_sum ?_
            intro j _
            exact PEqualNP.Outside.L_gct_149.digits2_sum_le (α j)
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro j _
    have hpow : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) j.isLt
    calc
      2 * (α j * 2 ^ (j : ℕ)) = α j * 2 ^ ((j : ℕ) + 1) := by
        rw [pow_succ, Nat.mul_comm 2, Nat.mul_assoc]
      _ ≤ α j * 2 ^ n := Nat.mul_le_mul_left (α j) hpow
