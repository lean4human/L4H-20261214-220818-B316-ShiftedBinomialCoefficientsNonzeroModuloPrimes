import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (a b α β : ℤ) (p : ℕ),
    0 < b → b < a → p.Prime → ¬ ((p : ℤ) ∣ a) →
      ∃ n : ℕ,
        let upper := a * (n : ℤ) + α
        let lower := b * (n : ℤ) + β
        0 < n ∧ 0 ≤ upper ∧ 0 ≤ lower ∧
          ¬ (p ∣ Nat.choose (Int.toNat upper) (Int.toNat lower))
