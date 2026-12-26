import Target
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

private def primeMask : ℕ := 0x800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private def haslerMask : ℕ := 0x10000000400000000000000000000000000080000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000010000002000000000000000000400000000000000000000000000000400000000002000000080000000000000000010000000410000000000000000000000000002080000000000000000002000000000004000080000000000002000400480010000000002000410000000002000010080000400000000080800000000080000000400000000080000000000000082000000080000400000010000000010000000000410080010000000400002000021b8a

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def isPrimeTrial (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun p => decide (n < p * p) || (n % p != 0))

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by
  decide

private lemma smallPrimes_complete {q : ℕ} (hq : Nat.Prime q) (hbound : q ≤ 62) :
    q ∈ smallPrimes := by
  have hcheck : ∀ n < 63, (decide (n ∈ smallPrimes) = false) →
      (n < 2 ∨ ∃ d ∈ [2, 3, 5, 7], d < n ∧ n % d = 0) := by
    decide
  by_contra hnot
  have h1 := hcheck q (by omega) (by simp [hnot])
  rcases h1 with hlt | ⟨d, hd, hdn, hmod⟩
  · have := hq.two_le; omega
  · have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hq.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma isPrimeTrial_iff {n : ℕ} (hn : n ≤ 3946) :
    isPrimeTrial n = true ↔ Nat.Prime n := by
  simp only [isPrimeTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨h2, hall⟩
    rw [Nat.prime_def_lt']
    refine ⟨h2, fun m hm2 hmn hdvd => ?_⟩
    set q := n.minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
    have hq_sq : q * q ≤ n := by
      have hnotp : ¬ Nat.Prime n := by
        intro hp
        rcases hp.eq_one_or_self_of_dvd m hdvd with rfl | rfl <;> omega
      have hsq := Nat.minFac_sq_le_self (by omega) hnotp
      simpa [sq] using hsq
    have hq_le : q ≤ 62 := by nlinarith
    have hq_mem : q ∈ smallPrimes := smallPrimes_complete hq_prime hq_le
    rcases hall q hq_mem with hlt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun p hp_mem => ?_⟩
    by_cases hlt : n < p * p
    · exact Or.inl hlt
    · right
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hp_prime : Nat.Prime p := smallPrimes_prime p hp_mem
      rcases hp.eq_one_or_self_of_dvd p hdvd with rfl | rfl
      · exact hp_prime.ne_one rfl
      · have hp2 : 2 ≤ p := hp_prime.two_le
        nlinarith

private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)

private lemma allPow2_sound (f : ℕ → Bool) :
    ∀ (d lo : ℕ), allPow2 f d lo = true → ∀ n, lo ≤ n → n < lo + 2 ^ d → f n = true
  | 0, lo, h, n, hlo, hhi => by
    have : n = lo := by omega
    subst this
    exact h
  | d + 1, lo, h, n, hlo, hhi => by
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hlt : n < lo + 2 ^ d
    · exact allPow2_sound f d lo h.1 n hlo hlt
    · exact allPow2_sound f d (lo + 2 ^ d) h.2 n (by omega) (by omega)

private lemma primeMask_eq_trial :
    allPow2 (fun n => decide (3946 < n) || (Nat.testBit primeMask n == isPrimeTrial n)) 12 0 = true := by
  rfl

private lemma testBit_primeMask_iff {n : ℕ} (hn : n ≤ 3946) :
    Nat.testBit primeMask n = true ↔ Nat.Prime n := by
  have h := allPow2_sound _ 12 0 primeMask_eq_trial n (Nat.zero_le n) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with hgt | heq
  · omega
  · rw [heq]
    exact isPrimeTrial_iff hn

private def filterPow2 (f : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, lo => if f lo then [lo] else []
  | d + 1, lo => filterPow2 f d lo ++ filterPow2 f d (lo + 2 ^ d)

private lemma mem_filterPow2 (f : ℕ → Bool) :
    ∀ (d lo x : ℕ), x ∈ filterPow2 f d lo ↔ lo ≤ x ∧ x < lo + 2 ^ d ∧ f x = true
  | 0, lo, x => by
    simp only [filterPow2, pow_zero]
    cases hfx : f lo
    · simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
      intro h1 h2 h3
      have hxeq : x = lo := by omega
      subst hxeq
      simp [hfx] at h3
    · simp only [↓reduceIte, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨le_refl _, by omega, hfx⟩
      · rintro ⟨h1, h2, _⟩; omega
  | d + 1, lo, x => by
    simp only [filterPow2, List.mem_append, mem_filterPow2 f d]
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> exact ⟨by omega, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hlt : x < lo + 2 ^ d
      · exact Or.inl ⟨h1, hlt, h3⟩
      · exact Or.inr ⟨by omega, by omega, h3⟩

private lemma pairwise_filterPow2 (f : ℕ → Bool) :
    ∀ (d lo : ℕ), (filterPow2 f d lo).Pairwise (· < ·)
  | 0, lo => by
    simp only [filterPow2]
    cases f lo <;> simp
  | d + 1, lo => by
    simp only [filterPow2, List.pairwise_append]
    refine ⟨pairwise_filterPow2 f d lo, pairwise_filterPow2 f d (lo + 2 ^ d), ?_⟩
    intro a ha b hb
    rw [mem_filterPow2] at ha hb
    omega

private def isOddPrimePred (p : ℕ) : Bool :=
  decide (3 ≤ p) && decide (p ≤ 1973) && Nat.testBit primeMask p

private def oddP0 : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]
private def oddP1 : List ℕ := [257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509]
private def oddP2 : List ℕ := [521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761]
private def oddP3 : List ℕ := [769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021]
private def oddP4 : List ℕ := [1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279]
private def oddP5 : List ℕ := [1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531]
private def oddP6 : List ℕ := [1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789]
private def oddP7 : List ℕ := [1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973]

private lemma oddP0_eq : oddP0 = filterPow2 isOddPrimePred 8 0 := by rfl
private lemma oddP1_eq : oddP1 = filterPow2 isOddPrimePred 8 256 := by rfl
private lemma oddP2_eq : oddP2 = filterPow2 isOddPrimePred 8 512 := by rfl
private lemma oddP3_eq : oddP3 = filterPow2 isOddPrimePred 8 768 := by rfl
private lemma oddP4_eq : oddP4 = filterPow2 isOddPrimePred 8 1024 := by rfl
private lemma oddP5_eq : oddP5 = filterPow2 isOddPrimePred 8 1280 := by rfl
private lemma oddP6_eq : oddP6 = filterPow2 isOddPrimePred 8 1536 := by rfl
private lemma oddP7_eq : oddP7 = filterPow2 isOddPrimePred 8 1792 := by rfl

private lemma oddP_all_eq :
    oddP0 ++ oddP1 ++ oddP2 ++ oddP3 ++ oddP4 ++ oddP5 ++ oddP6 ++ oddP7 =
      filterPow2 isOddPrimePred 11 0 := by
  rw [oddP0_eq, oddP1_eq, oddP2_eq, oddP3_eq, oddP4_eq, oddP5_eq, oddP6_eq, oddP7_eq]
  change ((((filterPow2 isOddPrimePred 8 0 ++ filterPow2 isOddPrimePred 8 256) ++
    filterPow2 isOddPrimePred 8 512) ++ filterPow2 isOddPrimePred 8 768) ++
    filterPow2 isOddPrimePred 8 1024) ++ filterPow2 isOddPrimePred 8 1280 ++
    filterPow2 isOddPrimePred 8 1536 ++ filterPow2 isOddPrimePred 8 1792 =
    ((filterPow2 isOddPrimePred 8 0 ++ filterPow2 isOddPrimePred 8 256) ++
      (filterPow2 isOddPrimePred 8 512 ++ filterPow2 isOddPrimePred 8 768)) ++
    ((filterPow2 isOddPrimePred 8 1024 ++ filterPow2 isOddPrimePred 8 1280) ++
      (filterPow2 isOddPrimePred 8 1536 ++ filterPow2 isOddPrimePred 8 1792))
  simp only [List.append_assoc]

private lemma oddP0_pw : oddP0.Pairwise (· < ·) := oddP0_eq ▸ pairwise_filterPow2 _ 8 0
private lemma oddP1_pw : oddP1.Pairwise (· < ·) := oddP1_eq ▸ pairwise_filterPow2 _ 8 256
private lemma oddP2_pw : oddP2.Pairwise (· < ·) := oddP2_eq ▸ pairwise_filterPow2 _ 8 512
private lemma oddP3_pw : oddP3.Pairwise (· < ·) := oddP3_eq ▸ pairwise_filterPow2 _ 8 768
private lemma oddP4_pw : oddP4.Pairwise (· < ·) := oddP4_eq ▸ pairwise_filterPow2 _ 8 1024
private lemma oddP5_pw : oddP5.Pairwise (· < ·) := oddP5_eq ▸ pairwise_filterPow2 _ 8 1280
private lemma oddP6_pw : oddP6.Pairwise (· < ·) := oddP6_eq ▸ pairwise_filterPow2 _ 8 1536
private lemma oddP7_pw : oddP7.Pairwise (· < ·) := oddP7_eq ▸ pairwise_filterPow2 _ 8 1792

private def countPairsFrom (k : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | p :: ps, acc =>
    if k < p then acc
    else countPairsFrom k ps (if Nat.testBit primeMask (2 * k - p) then acc + 1 else acc)

private lemma countPairsFrom_eq (k : ℕ) :
    ∀ (l : List ℕ) (acc : ℕ), l.Pairwise (· < ·) →
      countPairsFrom k l acc =
        acc + (l.filter (fun p => decide (p ≤ k) && Nat.testBit primeMask (2 * k - p))).length
  | [], acc, _ => by simp [countPairsFrom]
  | p :: ps, acc, hpw => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hlt, hpw'⟩
    simp only [countPairsFrom]
    by_cases hk : k < p
    · simp only [hk, ↓reduceIte]
      have hfil : (p :: ps).filter (fun q => decide (q ≤ k) && Nat.testBit primeMask (2 * k - q)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro hqk
        rcases List.mem_cons.mp hq with rfl | hq'
        · omega
        · have := hlt q hq'; omega
      simp [hfil]
    · simp only [hk, ↓reduceIte]
      have hpk : p ≤ k := by omega
      rw [countPairsFrom_eq k ps _ hpw']
      simp only [List.filter_cons, hpk, decide_true, Bool.true_and]
      cases Nat.testBit primeMask (2 * k - p)
      · simp
      · simp only [↓reduceIte, List.length_cons]; omega

private def oddPairFast (k : ℕ) : ℕ :=
  countPairsFrom k oddP0 0 + countPairsFrom k oddP1 0 +
  countPairsFrom k oddP2 0 + countPairsFrom k oddP3 0 +
  countPairsFrom k oddP4 0 + countPairsFrom k oddP5 0 +
  countPairsFrom k oddP6 0 + countPairsFrom k oddP7 0

private lemma oddPairCount_eq_fast {k : ℕ} (hk : k ≤ 1973) :
    oddPairCount k = oddPairFast k := by
  unfold oddPairFast
  rw [countPairsFrom_eq k oddP0 0 oddP0_pw,
      countPairsFrom_eq k oddP1 0 oddP1_pw,
      countPairsFrom_eq k oddP2 0 oddP2_pw,
      countPairsFrom_eq k oddP3 0 oddP3_pw,
      countPairsFrom_eq k oddP4 0 oddP4_pw,
      countPairsFrom_eq k oddP5 0 oddP5_pw,
      countPairsFrom_eq k oddP6 0 oddP6_pw,
      countPairsFrom_eq k oddP7 0 oddP7_pw]
  simp only [Nat.zero_add]
  have hlen :
      (oddP0.filter (fun p => decide (p ≤ k) && Nat.testBit primeMask (2 * k - p))).length +
      (oddP1.filter (fun p => decide (p ≤ k) && Nat.testBit primeMask (2 * k - p))).length +
      (oddP2.filter (fun p => decide (p ≤ k) && Nat.testBit primeMask (2 * k - p))).length +
      (oddP3.filter (fun p => decide (p ≤ k) && Nat.testBit primeMask (2 * k - p))).length +
      (oddP4.filter (fun p => decide (p ≤ k) && Nat.testBit primeMask (2 * k - p))).length +
      (oddP5.filter (fun p => decide (p ≤ k) && Nat.testBit primeMask (2 * k - p))).length +
      (oddP6.filter (fun p => decide (p ≤ k) && Nat.testBit primeMask (2 * k - p))).length +
      (oddP7.filter (fun p => decide (p ≤ k) && Nat.testBit primeMask (2 * k - p))).length =
      ((filterPow2 isOddPrimePred 11 0).filter
        (fun p => decide (p ≤ k) && Nat.testBit primeMask (2 * k - p))).length := by
    rw [← oddP_all_eq]
    simp only [List.filter_append, List.length_append]
  rw [hlen]
  unfold oddPairCount
  have hnd : ((filterPow2 isOddPrimePred 11 0).filter
      (fun p => decide (p ≤ k) && Nat.testBit primeMask (2 * k - p))).Nodup :=
    List.Nodup.filter _ ((pairwise_filterPow2 _ 11 0).imp (fun h => Nat.ne_of_lt h))
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, mem_filterPow2, isOddPrimePred]
  constructor
  · rintro ⟨hpk, h3, hp, h2k⟩
    exact ⟨⟨Nat.zero_le p, by omega, ⟨h3, by omega⟩, (testBit_primeMask_iff (by omega)).mpr hp⟩,
      by omega, (testBit_primeMask_iff (by omega)).mpr h2k⟩
  · rintro ⟨⟨_, _, ⟨h3, _⟩, hp⟩, hpk, h2k⟩
    exact ⟨by omega, h3, (testBit_primeMask_iff (by omega)).mp hp,
      (testBit_primeMask_iff (by omega)).mp h2k⟩

private lemma haslerMask_eq_filter :
    haslerIndices = filterPow2 (fun k => Nat.testBit haslerMask k) 11 0 := by
  rfl

private lemma mem_haslerIndices_iff {k : ℕ} (hk : k ≤ 1972) :
    k ∈ haslerIndices ↔ Nat.testBit haslerMask k = true := by
  rw [haslerMask_eq_filter, mem_filterPow2]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨Nat.zero_le k, by omega, h⟩⟩

private lemma haslerIndices_len : haslerIndices.length = 55 := by
  rfl

private lemma haslerIndices_pw : haslerIndices.Pairwise (· < ·) := by
  decide

private def sweepPred (k : ℕ) : Bool :=
  if decide (1 ≤ k) && decide (k ≤ 1972) then
    (oddPairFast k == oddPairFast (k + 1)) == Nat.testBit haslerMask k
  else true

private lemma sweep0 : allPow2 sweepPred 8 0 = true := by rfl
private lemma sweep1 : allPow2 sweepPred 8 256 = true := by rfl
private lemma sweep2 : allPow2 sweepPred 8 512 = true := by rfl
private lemma sweep3 : allPow2 sweepPred 8 768 = true := by rfl
private lemma sweep4a : allPow2 sweepPred 7 1024 = true := by rfl
private lemma sweep4b : allPow2 sweepPred 7 1152 = true := by rfl
private lemma sweep5a : allPow2 sweepPred 7 1280 = true := by rfl
private lemma sweep5b : allPow2 sweepPred 7 1408 = true := by rfl
private lemma sweep6a : allPow2 sweepPred 7 1536 = true := by rfl
private lemma sweep6b : allPow2 sweepPred 7 1664 = true := by rfl
private lemma sweep7a : allPow2 sweepPred 7 1792 = true := by rfl
private lemma sweep7b : allPow2 sweepPred 7 1920 = true := by rfl

private lemma allPow2_combine {f : ℕ → Bool} {d lo mid : ℕ}
    (hmid : mid = lo + 2 ^ d)
    (h1 : allPow2 f d lo = true) (h2 : allPow2 f d mid = true) :
    allPow2 f (d + 1) lo = true := by
  subst hmid
  simp [allPow2, h1, h2]

private lemma sweep4 : allPow2 sweepPred 8 1024 = true := allPow2_combine rfl sweep4a sweep4b
private lemma sweep5 : allPow2 sweepPred 8 1280 = true := allPow2_combine rfl sweep5a sweep5b
private lemma sweep6 : allPow2 sweepPred 8 1536 = true := allPow2_combine rfl sweep6a sweep6b
private lemma sweep7 : allPow2 sweepPred 8 1792 = true := allPow2_combine rfl sweep7a sweep7b

private lemma sweep_all_ok : allPow2 sweepPred 11 0 = true :=
  allPow2_combine rfl
    (allPow2_combine rfl (allPow2_combine rfl sweep0 sweep1) (allPow2_combine rfl sweep2 sweep3))
    (allPow2_combine rfl (allPow2_combine rfl sweep4 sweep5) (allPow2_combine rfl sweep6 sweep7))

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨haslerIndices_len, haslerIndices_pw, fun k hk1 hk2 => ?_⟩
  rw [oddPairCount_eq_fast (by omega), oddPairCount_eq_fast (by omega),
      mem_haslerIndices_iff hk2]
  have h := allPow2_sound sweepPred 11 0 sweep_all_ok k (Nat.zero_le k) (by omega)
  simp only [sweepPred, hk1, hk2, decide_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at h
  rw [← h, beq_iff_eq]
