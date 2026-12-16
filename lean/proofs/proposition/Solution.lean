import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨n, hn, _, _, hnd⟩ := h 3 1 (-1) 0 2
    (by decide) (by decide) Nat.prime_two (by decide)
  have hu : (3 * (n : ℤ) + -1).toNat = 3*n-1 := by omega
  have hl : (1 * (n : ℤ) + 0).toNat = n := by simp
  rw [hu, hl] at hnd
  have hstep := Nat.choose_mul_succ_eq (3*n-1) n
  rw [show 3*n-1+1=3*n by omega, show 3*n-n=2*n by omega] at hstep
  have hcancel : (3*n-1).choose n * 3 = (3*n).choose n * 2 := by
    apply Nat.eq_of_mul_eq_mul_right hn
    simpa only [mul_assoc] using hstep
  have hprod : 2 ∣ (3*n-1).choose n * 3 := by
    rw [hcancel]
    exact Nat.dvd_mul_left _ _
  exact hnd ((Nat.prime_two.dvd_mul.mp hprod).resolve_right (by decide))
