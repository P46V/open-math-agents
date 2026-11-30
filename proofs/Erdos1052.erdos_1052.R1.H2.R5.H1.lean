import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5

/-! Original proof: @Hankyone; shortened by @P46V using Codex.
An odd prime divisor of p + 1 also divides n, so minimality puts it between p and p + 1.
Both primes are odd, forcing equality, which contradicts divisibility of p + 1. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5.H1 := by
  intro n p hn hp hp2 hmin he
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa [he, add_comm] using
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with h | ⟨r, hr, hrd, hrodd⟩
  · exact h
  · have hr2 : r ≠ 2 := by grind
    have hrn := hrodd.coprime_two_right.dvd_of_dvd_mul_left (hrd.trans hdvd)
    have hle := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr2
    have hrle := Nat.le_of_dvd (by omega : 0 < p + 1) hrd
    obtain ⟨i, hi⟩ := hpp.odd_of_ne_two hp2
    obtain ⟨j, hj⟩ := hrodd
    have : r = p := by omega
    rw [this] at hrd
    exact (hpp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hrd)).elim
