module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce E. Sagan, "Rooted partitions and
   number-theoretic functions", arXiv:2310.19098v1, https://arxiv.org/abs/2310.19098v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19098.RootedPartition

/-!
# Partition Identities Connected with the Möbius Function

This module formalizes Section 3 (*"Connections with the Möbius function"*, `\label{cwm}`) and
items (3)–(4) of the main theorem (`\label{main}`) of Bruce E. Sagan, *"Rooted partitions and
number-theoretic functions"* (`arXiv:2310.19098v1`, `main.tex`).

## Main declarations

- **Smallest-prime-divisor parameter (`Nat`)**:
  - `Nat.smallestPrimeParam`, `Nat.smallestPrimeParam_def`, `Nat.smallestPrimeParam_zero`,
    `Nat.smallestPrimeParam_one`, `Nat.smallestPrimeParam_of_two_le`,
    `Nat.smallestPrimeParam_eq_top_iff`, `Nat.coe_le_smallestPrimeParam_iff`,
    `Nat.coe_lt_smallestPrimeParam_iff`, `Nat.two_le_of_smallestPrimeParam_le`,
    `Nat.two_le_of_smallestPrimeParam_lt`: the parameter $\pi(n) \in \mathrm{WithTop}\,\mathbb{N}$
    equal to `n.minFac` for $2 \le n$ and $\top$ otherwise.
  - `Nat.smallestPrimeParam_mul_minFac_of_le`, `Nat.smallestPrimeParam_mul_minFac_lt_div`,
    `Nat.moebius_div_minFac`, `Nat.not_minFac_dvd_of_smallestPrimeParam_lt`,
    `Nat.squarefree_mul_minFac_of_smallestPrimeParam_lt`,
    `Nat.smallestPrimeParam_mul_minFac_of_lt`, `Nat.smallestPrimeParam_mul_minFac_le_div`,
    `Nat.moebius_mul_minFac_of_smallestPrimeParam_lt`: arithmetic comparison, squarefreeness, and
    Möbius sign-flip lemmas for Cases 1 and 2.
- **First Möbius identity / third Merca–Schmidt identity (`Nat.RootedPartition`, `Nat.Partition`)**:
  - `Nat.RootedPartition.squarefreeRooted`, `Nat.RootedPartition.card_squarefreeRooted`,
    `Nat.RootedPartition.rootedMoebiusSign`,
    `Nat.RootedPartition.sum_rootedMoebiusSign_squarefreeRooted`: the squarefree-rooted finset
    $\mathcal{S}(m)$, its Möbius sign, and signed-sum reduction to $\sum_{k=1}^m S_k(m)\,\mu(k)$.
  - `Nat.RootedPartition.moebiusInvolution`, `Nat.RootedPartition.moebiusInvolution_def`,
    `Nat.RootedPartition.moebiusInvolution_of_not_squarefree`,
    `Nat.RootedPartition.moebiusInvolution_of_fixed`,
    `Nat.RootedPartition.moebiusInvolution_case1_spec`,
    `Nat.RootedPartition.moebiusInvolution_case2_spec`,
    `Nat.RootedPartition.moebiusInvolution_mem_squarefreeRooted`,
    `Nat.RootedPartition.moebiusInvolution_involutive`,
    `Nat.RootedPartition.moebiusInvolution_eq_self_iff_of_squarefree`,
    `Nat.RootedPartition.rootedMoebiusSign_moebiusInvolution_of_ne`,
    `Nat.RootedPartition.partitionEquivMoebiusFixedPoints`,
    `Nat.RootedPartition.partitionEquivMoebiusFixedPoints_apply_base_parts`,
    `Nat.RootedPartition.partitionEquivMoebiusFixedPoints_symm_apply_parts`: Sagan's sign-reversing
    involution on $\mathcal{S}(n + 1)$, its branch specifications, and the bijection between
    $\mathcal{P}(n)$ and its fixed points.
  - `Nat.RootedPartition.exampleMoebiusRooted16`, `Nat.RootedPartition.exampleMoebiusPartner16`,
    `Nat.RootedPartition.moebiusInvolution_exampleMoebiusRooted16`,
    `Nat.RootedPartition.moebiusInvolution_exampleMoebiusPartner16`: worked example in
    `RootedPartition 16`.
  - `Nat.Partition.card_partition_eq_sum_partCountSum_mul_moebius`:
    $p(n) = \sum_{k=1}^{n+1} S_k(n+1)\,\mu(k)$ (`\label{pS}`).
- **Second Möbius identity / fourth Merca–Schmidt identity (`Nat.RootedPartition`,
  `Nat.Partition`)**:
  - `Nat.RootedPartition.shiftedMoebiusSet`, `Nat.RootedPartition.shiftedMoebiusSign`,
    `Nat.RootedPartition.sum_shiftedMoebiusSign_eq`: the signed disjoint union $\mathcal{Q}(n)$ and
    its signed sum $p(n) + \sum_{k=2}^{n+2} \mu(k)\,S_k^{\ge 2}(n + 2)$.
  - `Nat.RootedPartition.threeRootedSingle`, `Nat.RootedPartition.threeRootedSingle_def`,
    `Nat.RootedPartition.threeRootedSingle_base_parts`,
    `Nat.RootedPartition.threeRootedSingle_root`, `Nat.RootedPartition.threeRootedSingle_rootIdx`,
    `Nat.RootedPartition.threeRootedSingle_tailCount`,
    `Nat.RootedPartition.threeRootedSingle_mem_shiftedMoebiusSet`,
    `Nat.RootedPartition.moebiusInvolution_threeRootedSingle_root`,
    `Nat.RootedPartition.moebiusInvolution_threeRootedSingle_smallestPart`,
    `Nat.RootedPartition.moebiusInvolution_threeRootedSingle_notMem`: boundary witness $(\hat{3})
    \in \mathcal{S}_3^{\ge 2}(3)$ for the prime-root Case 1 transition.
  - `Nat.RootedPartition.shiftedMoebiusInvolution`,
    `Nat.RootedPartition.shiftedMoebiusInvolution_inl_def`,
    `Nat.RootedPartition.shiftedMoebiusInvolution_inr_def`,
    `Nat.RootedPartition.shiftedMoebiusInvolution_inr_of_not_mem`,
    `Nat.RootedPartition.shiftedMoebiusInvolution_inr_of_prime_case1`,
    `Nat.RootedPartition.shiftedMoebiusInvolution_inr_of_not_prime_case1`,
    `Nat.RootedPartition.shiftedMoebiusInvolution_inl_spec`,
    `Nat.RootedPartition.shiftedMoebiusInvolution_mem`,
    `Nat.RootedPartition.shiftedMoebiusInvolution_involutive`,
    `Nat.RootedPartition.shiftedMoebiusInvolution_ne_self`,
    `Nat.RootedPartition.shiftedMoebiusSign_shiftedMoebiusInvolution`,
    `Nat.Partition.card_partition_add_sum_moebius_mul_restrictedPartCountSum_eq_zero`,
    `Nat.Partition.card_partition_eq_neg_sum_moebius_mul_restrictedPartCountSum`: fixed-point-free
    sign-reversing involution on $\mathcal{Q}(n)$, its branch specifications, and
    $p(n) = -\sum_{k=2}^{n+2} \mu(k)\,S_k^{\ge 2}(n+2)$.

## Source correspondence

- `main.tex`, Section 1 (`\label{main}`, lines 667–676) and
  Section 3 (`\label{cwm}`, lines 894–1060):
  - Sign-reversing cancellation `\eqref{io}` (lines 899–915): upstream
    `Finset.sum_eq_card_fixedPoints_of_signReversing` and
    `Finset.sum_eq_zero_of_fixedPointFree_signReversing`.
  - Parameter $\pi(n)$ (lines 918–922): `Nat.smallestPrimeParam` and comparison lemmas.
  - First Möbius identity `\label{pS}` and $n = 15$ example (lines 924–1019):
    `Nat.RootedPartition.squarefreeRooted`, `Nat.RootedPartition.moebiusInvolution`,
    `Nat.RootedPartition.partitionEquivMoebiusFixedPoints`,
    `Nat.RootedPartition.exampleMoebiusRooted16`,
    `Nat.Partition.card_partition_eq_sum_partCountSum_mul_moebius`.
  - Second Möbius identity on $\mathcal{Q}(n)$ (lines 1023–1059):
    `Nat.RootedPartition.shiftedMoebiusSet`, `Nat.RootedPartition.shiftedMoebiusInvolution`,
    `Nat.Partition.card_partition_eq_neg_sum_moebius_mul_restrictedPartCountSum`.

-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2310_19098

/-! ### Section 1: Smallest-Prime-Divisor Parameter $\pi(n)$ -/

/-- The smallest-prime-divisor parameter $\pi(n) \in \mathrm{WithTop}\,\mathbb{N}$, equal to the
smallest prime factor `n.minFac` for `2 ≤ n` and `⊤` ($\infty$) otherwise. -/
def smallestPrimeParam (n : ℕ) : WithTop ℕ := if 2 ≤ n then (n.minFac : WithTop ℕ) else ⊤

/-- Definitional unfolding of `Nat.smallestPrimeParam`. -/
theorem smallestPrimeParam_def (n : ℕ) :
    smallestPrimeParam n = if 2 ≤ n then (n.minFac : WithTop ℕ) else ⊤ := rfl

@[simp] theorem smallestPrimeParam_zero : smallestPrimeParam 0 = ⊤ := rfl

@[simp] theorem smallestPrimeParam_one : smallestPrimeParam 1 = ⊤ := rfl

/-- For `2 ≤ n`, `smallestPrimeParam n` coerces `n.minFac` into `WithTop ℕ`. -/
theorem smallestPrimeParam_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    smallestPrimeParam n = (n.minFac : WithTop ℕ) := ite_eq_left hn

/-- For `1 ≤ n`, `smallestPrimeParam n = ⊤` if and only if `n = 1`. -/
theorem smallestPrimeParam_eq_top_iff {n : ℕ} (hn : 1 ≤ n) :
    smallestPrimeParam n = ⊤ ↔ n = 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rw [smallestPrimeParam_of_two_le hn2]
    exact ⟨fun h ↦ absurd h WithTop.coe_ne_top, fun h ↦ by omega⟩

/-- If `1 ≤ k`, `1 ≤ m`, `¬(k = 1 ∧ m = 1)`, and `smallestPrimeParam k ≤ smallestPrimeParam m`,
then `2 ≤ k`. -/
theorem two_le_of_smallestPrimeParam_le {k m : ℕ} (hk1 : 1 ≤ k) (hm1 : 1 ≤ m)
    (hnfix : ¬(k = 1 ∧ m = 1)) (hle : smallestPrimeParam k ≤ smallestPrimeParam m) : 2 ≤ k := by
  by_contra hlt
  have hk_eq : k = 1 := by omega
  rw [hk_eq, smallestPrimeParam_one, top_le_iff, smallestPrimeParam_eq_top_iff hm1] at hle
  exact hnfix ⟨hk_eq, hle⟩

/-- If `1 ≤ m` and `smallestPrimeParam m < smallestPrimeParam k`, then `2 ≤ m`. -/
theorem two_le_of_smallestPrimeParam_lt {k m : ℕ} (hm1 : 1 ≤ m)
    (hlt : smallestPrimeParam m < smallestPrimeParam k) : 2 ≤ m := by
  by_contra hlt'
  have hm_eq : m = 1 := by omega
  rw [hm_eq, smallestPrimeParam_one] at hlt
  exact not_top_lt hlt

/-- For `1 ≤ m`, `(p : WithTop ℕ) ≤ smallestPrimeParam m` holds if and only if `p` does not exceed
any prime divisor of `m`. -/
theorem coe_le_smallestPrimeParam_iff {m p : ℕ} (hm : 1 ≤ m) :
    (p : WithTop ℕ) ≤ smallestPrimeParam m ↔ ∀ q : ℕ, q.Prime → q ∣ m → p ≤ q := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [smallestPrimeParam_one]
    exact iff_of_true le_top fun _ hq hdiv ↦ absurd hdiv hq.not_dvd_one
  · rw [smallestPrimeParam_of_two_le hm2]
    refine ⟨fun h q hq hdiv ↦ (WithTop.coe_le_coe.mp h).trans
        (Nat.minFac_le_of_dvd hq.two_le hdiv),
      fun h ↦ WithTop.coe_le_coe.mpr (h m.minFac (Nat.minFac_prime (by omega)) m.minFac_dvd)⟩

/-- For `1 ≤ m`, `(p : WithTop ℕ) < smallestPrimeParam m` holds if and only if `p` is strictly
smaller than every prime divisor of `m`. -/
theorem coe_lt_smallestPrimeParam_iff {m p : ℕ} (hm : 1 ≤ m) :
    (p : WithTop ℕ) < smallestPrimeParam m ↔ ∀ q : ℕ, q.Prime → q ∣ m → p < q := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [smallestPrimeParam_one]
    exact iff_of_true (WithTop.coe_lt_top p) fun _ hq hdiv ↦ absurd hdiv hq.not_dvd_one
  · rw [smallestPrimeParam_of_two_le hm2]
    refine ⟨fun h q hq hdiv ↦ (WithTop.coe_lt_coe.mp h).trans_le
        (Nat.minFac_le_of_dvd hq.two_le hdiv),
      fun h ↦ WithTop.coe_lt_coe.mpr (h m.minFac (Nat.minFac_prime (by omega)) m.minFac_dvd)⟩

private lemma not_minFac_dvd_div_minFac {k : ℕ} (hk : Squarefree k) (hk2 : 2 ≤ k) :
    ¬(k.minFac ∣ k / k.minFac) := fun hdvd ↦ by
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hmul : k.minFac * k.minFac ∣ k := by
    simpa [Nat.mul_div_cancel' k.minFac_dvd] using Nat.mul_dvd_mul_left k.minFac hdvd
  exact hp.not_isUnit (hk k.minFac hmul)

/-- When `2 ≤ k`, `1 ≤ m`, and `smallestPrimeParam k ≤ smallestPrimeParam m`, multiplying `m` by
`k.minFac` yields smallest prime divisor `k.minFac`. -/
theorem smallestPrimeParam_mul_minFac_of_le {k m : ℕ} (hk2 : 2 ≤ k) (hm1 : 1 ≤ m)
    (hle : smallestPrimeParam k ≤ smallestPrimeParam m) :
    smallestPrimeParam (m * k.minFac) = (k.minFac : WithTop ℕ) := by
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hmp2 : 2 ≤ m * k.minFac := by have := hp.two_le; nlinarith
  rw [smallestPrimeParam_of_two_le hk2, coe_le_smallestPrimeParam_iff hm1] at hle
  rw [smallestPrimeParam_of_two_le hmp2]
  refine congrArg (fun x : ℕ ↦ (x : WithTop ℕ))
    (le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left k.minFac m)) ?_)
  have hr : (m * k.minFac).minFac.Prime := Nat.minFac_prime (by omega)
  exact (hr.dvd_mul.mp (m * k.minFac).minFac_dvd).elim (hle _ hr)
    fun hrp ↦ ((Nat.prime_dvd_prime_iff_eq hr hp).mp hrp).ge

/-- When `Squarefree k`, `2 ≤ k`, `1 ≤ m`, and `smallestPrimeParam k ≤ smallestPrimeParam m`,
`smallestPrimeParam (m * k.minFac)` is strictly less than `smallestPrimeParam (k / k.minFac)`. -/
theorem smallestPrimeParam_mul_minFac_lt_div {k m : ℕ} (hk : Squarefree k) (hk2 : 2 ≤ k)
    (hm1 : 1 ≤ m) (hle : smallestPrimeParam k ≤ smallestPrimeParam m) :
    smallestPrimeParam (m * k.minFac) < smallestPrimeParam (k / k.minFac) := by
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hdiv_pos := Nat.div_pos (Nat.le_of_dvd (by omega) k.minFac_dvd) hp.pos
  rw [smallestPrimeParam_mul_minFac_of_le hk2 hm1 hle, coe_lt_smallestPrimeParam_iff hdiv_pos]
  intro q hq hqdvd
  have hp_le_q := Nat.minFac_le_of_dvd hq.two_le (hqdvd.trans (Nat.div_dvd_of_dvd k.minFac_dvd))
  have hne : k.minFac ≠ q := fun heq ↦ not_minFac_dvd_div_minFac hk hk2 (heq ▸ hqdvd)
  omega

/-- Dividing a squarefree integer `k ≥ 2` by `k.minFac` negates `ArithmeticFunction.moebius`. -/
theorem moebius_div_minFac {k : ℕ} (hk : Squarefree k) (hk2 : 2 ≤ k) :
    ArithmeticFunction.moebius (k / k.minFac) = -ArithmeticFunction.moebius k := by
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hcop := hp.coprime_iff_not_dvd.mpr (not_minFac_dvd_div_minFac hk hk2)
  have hmoeb : ArithmeticFunction.moebius k = -ArithmeticFunction.moebius (k / k.minFac) := by
    conv_lhs => rw [(Nat.mul_div_cancel' k.minFac_dvd).symm]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]
  omega

/-- When `1 ≤ k`, `2 ≤ m`, and `smallestPrimeParam m < smallestPrimeParam k`, `m.minFac` does not
divide `k`. -/
theorem not_minFac_dvd_of_smallestPrimeParam_lt {k m : ℕ} (hk1 : 1 ≤ k) (hm2 : 2 ≤ m)
    (hlt : smallestPrimeParam m < smallestPrimeParam k) : ¬(m.minFac ∣ k) := by
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  rw [smallestPrimeParam_of_two_le hm2, coe_lt_smallestPrimeParam_iff hk1] at hlt
  exact fun hdvd ↦ (lt_irrefl m.minFac) (hlt m.minFac hq hdvd)

/-- When `Squarefree k`, `1 ≤ k`, `2 ≤ m`, and `smallestPrimeParam m < smallestPrimeParam k`,
`k * m.minFac` remains squarefree. -/
theorem squarefree_mul_minFac_of_smallestPrimeParam_lt {k m : ℕ} (hk : Squarefree k)
    (hk1 : 1 ≤ k) (hm2 : 2 ≤ m) (hlt : smallestPrimeParam m < smallestPrimeParam k) :
    Squarefree (k * m.minFac) := by
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hcop : k.Coprime m.minFac :=
    (hq.coprime_iff_not_dvd.mpr (not_minFac_dvd_of_smallestPrimeParam_lt hk1 hm2 hlt)).symm
  exact (Nat.squarefree_mul hcop).mpr ⟨hk, hq.squarefree⟩

/-- When `1 ≤ k`, `2 ≤ m`, and `smallestPrimeParam m < smallestPrimeParam k`, multiplying `k` by
`m.minFac` yields smallest prime divisor `m.minFac`. -/
theorem smallestPrimeParam_mul_minFac_of_lt {k m : ℕ} (hk1 : 1 ≤ k) (hm2 : 2 ≤ m)
    (hlt : smallestPrimeParam m < smallestPrimeParam k) :
    smallestPrimeParam (k * m.minFac) = (m.minFac : WithTop ℕ) := by
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hkq2 : 2 ≤ k * m.minFac := by have := hq.two_le; nlinarith
  rw [smallestPrimeParam_of_two_le hm2, coe_lt_smallestPrimeParam_iff hk1] at hlt
  rw [smallestPrimeParam_of_two_le hkq2]
  refine congrArg (fun x : ℕ ↦ (x : WithTop ℕ))
    (le_antisymm (Nat.minFac_le_of_dvd hq.two_le (dvd_mul_left m.minFac k)) ?_)
  have hr : (k * m.minFac).minFac.Prime := Nat.minFac_prime (by omega)
  exact (hr.dvd_mul.mp (k * m.minFac).minFac_dvd).elim (fun hrk ↦ (hlt _ hr hrk).le)
    fun hrq ↦ ((Nat.prime_dvd_prime_iff_eq hr hq).mp hrq).ge

/-- When `1 ≤ k`, `2 ≤ m`, and `smallestPrimeParam m < smallestPrimeParam k`,
`smallestPrimeParam (k * m.minFac)` is at most `smallestPrimeParam (m / m.minFac)`. -/
theorem smallestPrimeParam_mul_minFac_le_div {k m : ℕ} (hk1 : 1 ≤ k) (hm2 : 2 ≤ m)
    (hlt : smallestPrimeParam m < smallestPrimeParam k) :
    smallestPrimeParam (k * m.minFac) ≤ smallestPrimeParam (m / m.minFac) := by
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdiv_pos := Nat.div_pos (Nat.le_of_dvd (by omega) m.minFac_dvd) hq.pos
  rw [smallestPrimeParam_mul_minFac_of_lt hk1 hm2 hlt, coe_le_smallestPrimeParam_iff hdiv_pos]
  exact fun _ hr hrdvd ↦
    Nat.minFac_le_of_dvd hr.two_le (hrdvd.trans (Nat.div_dvd_of_dvd m.minFac_dvd))

/-- When `1 ≤ k`, `2 ≤ m`, and `smallestPrimeParam m < smallestPrimeParam k`, multiplying `k` by
`m.minFac` negates `ArithmeticFunction.moebius`. -/
theorem moebius_mul_minFac_of_smallestPrimeParam_lt {k m : ℕ} (hk1 : 1 ≤ k) (hm2 : 2 ≤ m)
    (hlt : smallestPrimeParam m < smallestPrimeParam k) :
    ArithmeticFunction.moebius (k * m.minFac) = -ArithmeticFunction.moebius k := by
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hcop : k.Coprime m.minFac :=
    (hq.coprime_iff_not_dvd.mpr (not_minFac_dvd_of_smallestPrimeParam_lt hk1 hm2 hlt)).symm
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime hq, mul_neg_one]

/-! ### Section 2: First Möbius Identity and Sagan's Sign-Reversing Involution -/

namespace RootedPartition

/-- The finite set $\mathcal{S}(m)$ of rooted partitions of `m` whose root part is squarefree. -/
def squarefreeRooted (m : ℕ) : Finset (RootedPartition m) :=
  Finset.univ.filter fun μ ↦ Squarefree μ.root

/-- Definitional unfolding of `RootedPartition.squarefreeRooted`. -/
theorem squarefreeRooted_def (m : ℕ) :
    squarefreeRooted m = Finset.univ.filter fun μ ↦ Squarefree μ.root := rfl

@[simp, grind =]
theorem mem_squarefreeRooted {m : ℕ} {μ : RootedPartition m} :
    μ ∈ squarefreeRooted m ↔ Squarefree μ.root := by simp [squarefreeRooted_def]

private lemma squarefreeRooted_eq_biUnion (m : ℕ) :
    squarefreeRooted m =
      ((Finset.Icc 1 m).filter Squarefree).biUnion fun k ↦ rootedAt k m := by
  ext μ
  simp only [mem_squarefreeRooted, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc,
    mem_rootedAt]
  exact ⟨fun hsq ↦ ⟨μ.root, ⟨⟨μ.one_le_root, μ.root_le⟩, hsq⟩, rfl⟩,
    fun ⟨_, ⟨_, hsq⟩, hk⟩ ↦ hk ▸ hsq⟩

/-- The cardinality of $\mathcal{S}(m)$ equals $\sum_{k} S_k(m)$ summed over squarefree parts
`1 ≤ k ≤ m`. -/
theorem card_squarefreeRooted (m : ℕ) :
    #(squarefreeRooted m) =
      ∑ k ∈ (Finset.Icc 1 m).filter Squarefree, Nat.Partition.partCountSum k m := by
  rw [squarefreeRooted_eq_biUnion, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun k _ ↦ card_rootedAt k m
  · exact fun _ _ _ _ hne ↦ disjoint_rootedAt hne

/-- The Möbius sign $\mathrm{sgn}(\mu) = \mu(\mathrm{root}(\mu))$ of a rooted partition `μ`. -/
def rootedMoebiusSign {m : ℕ} (μ : RootedPartition m) : ℤ := ArithmeticFunction.moebius μ.root

/-- Definitional unfolding of `RootedPartition.rootedMoebiusSign`. -/
theorem rootedMoebiusSign_def {m : ℕ} (μ : RootedPartition m) :
    rootedMoebiusSign μ = ArithmeticFunction.moebius μ.root := rfl

@[simp] theorem rootedMoebiusSign_eq_moebius {m : ℕ} (μ : RootedPartition m) :
    rootedMoebiusSign μ = ArithmeticFunction.moebius μ.root := rfl

/-- On `squarefreeRooted m`, `rootedMoebiusSign μ` equals `(-1) ^ μ.root.primeFactors.card`. -/
theorem rootedMoebiusSign_eq_neg_one_pow_of_mem {m : ℕ} {μ : RootedPartition m}
    (h : μ ∈ squarefreeRooted m) :
    rootedMoebiusSign μ = (-1 : ℤ) ^ μ.root.primeFactors.card := by
  rw [mem_squarefreeRooted] at h
  rw [rootedMoebiusSign_def, moebius_eq_ite_primeFactors_card, ite_eq_left h]

/-- Every element of `squarefreeRooted m` has Möbius sign `1` or `-1`. -/
theorem rootedMoebiusSign_eq_one_or_neg_one_of_mem {m : ℕ} {μ : RootedPartition m}
    (h : μ ∈ squarefreeRooted m) :
    rootedMoebiusSign μ = 1 ∨ rootedMoebiusSign μ = -1 := by
  rw [rootedMoebiusSign_eq_neg_one_pow_of_mem h]
  exact neg_one_pow_eq_or ℤ μ.root.primeFactors.card

/-- Summing `rootedMoebiusSign` over `squarefreeRooted m` yields
$\sum_{k=1}^m S_k(m)\,\mu(k)$. -/
theorem sum_rootedMoebiusSign_squarefreeRooted (m : ℕ) :
    ∑ μ ∈ squarefreeRooted m, rootedMoebiusSign μ =
      ∑ k ∈ Finset.Icc 1 m,
        (Nat.Partition.partCountSum k m : ℤ) * ArithmeticFunction.moebius k := by
  rw [squarefreeRooted_eq_biUnion, Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_rootedAt hne]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hsq : Squarefree k
  · rw [ite_eq_left hsq, Finset.sum_congr rfl fun μ hμ ↦ by
      rw [rootedMoebiusSign_def, mem_rootedAt.mp hμ]]
    rw [Finset.sum_const, card_rootedAt, nsmul_eq_mul]
  · rw [ite_eq_right hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, mul_zero]

/-- Sagan's sign-reversing Möbius involution $\iota$ on `RootedPartition m`: fixes partitions whose
root is not squarefree as well as partitions ending with $\hat{1}$ (`root = 1` and `tailCount = 1`),
and otherwise transfers the smallest prime factor between `μ.root` and `μ.tailCount` according to
whether `smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount` (Case 1) or
`smallestPrimeParam μ.tailCount < smallestPrimeParam μ.root` (Case 2). -/
def moebiusInvolution {m : ℕ} (μ : RootedPartition m) : RootedPartition m :=
  if _ : Squarefree μ.root then
    if hnfix : μ.root = 1 ∧ μ.tailCount = 1 then
      μ
    else if hle : smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount then
      let p := μ.root.minFac
      let k₁ := μ.root / p
      let m₁ := μ.tailCount * p
      have hk2 := two_le_of_smallestPrimeParam_le μ.one_le_root μ.one_le_tailCount hnfix hle
      have hp : p.Prime := Nat.minFac_prime (by omega)
      (prepend μ.tailComplement
        (replicateFirst m₁ k₁ (Nat.mul_pos μ.tailCount_pos hp.pos)
          (Nat.div_pos (Nat.le_of_dvd (by omega) μ.root.minFac_dvd) hp.pos))).cast
        (by
          have hprod : m₁ * k₁ = μ.tailCount * μ.root := by
            dsimp only [m₁, k₁, p]; rw [mul_assoc, Nat.mul_div_cancel' μ.root.minFac_dvd]
          have hle_m := μ.tailCount_mul_root_le; omega)
    else
      let q := μ.tailCount.minFac
      let k₂ := μ.root * q
      let m₂ := μ.tailCount / q
      have hm2 := two_le_of_smallestPrimeParam_lt μ.one_le_tailCount (lt_of_not_ge hle)
      have hq : q.Prime := Nat.minFac_prime (by omega)
      (prepend μ.tailComplement
        (replicateFirst m₂ k₂ (Nat.div_pos (Nat.le_of_dvd (by omega) μ.tailCount.minFac_dvd) hq.pos)
          (Nat.mul_pos μ.root_pos hq.pos))).cast
        (by
          have hprod : m₂ * k₂ = μ.tailCount * μ.root := by
            dsimp only [m₂, k₂, q]
            calc
              (μ.tailCount / μ.tailCount.minFac) * (μ.root * μ.tailCount.minFac)
                  = ((μ.tailCount / μ.tailCount.minFac) * μ.tailCount.minFac) * μ.root := by ring
              _ = μ.tailCount * μ.root := by rw [Nat.div_mul_cancel μ.tailCount.minFac_dvd]
          have hle_m := μ.tailCount_mul_root_le; omega)
  else
    μ

/-- Definitional unfolding of `RootedPartition.moebiusInvolution`. -/
theorem moebiusInvolution_def {m : ℕ} (μ : RootedPartition m) :
    moebiusInvolution μ =
      if _ : Squarefree μ.root then
        if hnfix : μ.root = 1 ∧ μ.tailCount = 1 then
          μ
        else if hle : smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount then
          have hk2 :=
            two_le_of_smallestPrimeParam_le μ.one_le_root μ.one_le_tailCount hnfix hle
          have hp : μ.root.minFac.Prime := Nat.minFac_prime (by omega)
          (prepend μ.tailComplement
            (replicateFirst (μ.tailCount * μ.root.minFac) (μ.root / μ.root.minFac)
              (Nat.mul_pos μ.tailCount_pos hp.pos)
              (Nat.div_pos (Nat.le_of_dvd (by omega) μ.root.minFac_dvd) hp.pos))).cast
            (by
              rw [mul_assoc, Nat.mul_div_cancel' μ.root.minFac_dvd]
              exact Nat.sub_add_cancel μ.tailCount_mul_root_le)
        else
          have hm2 := two_le_of_smallestPrimeParam_lt μ.one_le_tailCount (lt_of_not_ge hle)
          have hq : μ.tailCount.minFac.Prime := Nat.minFac_prime (by omega)
          (prepend μ.tailComplement
            (replicateFirst (μ.tailCount / μ.tailCount.minFac) (μ.root * μ.tailCount.minFac)
              (Nat.div_pos (Nat.le_of_dvd (by omega) μ.tailCount.minFac_dvd) hq.pos)
              (Nat.mul_pos μ.root_pos hq.pos))).cast
            (by
              rw [mul_left_comm, Nat.div_mul_cancel μ.tailCount.minFac_dvd, mul_comm μ.root]
              exact Nat.sub_add_cancel μ.tailCount_mul_root_le)
      else
        μ := rfl

private lemma tailComplement_parts_add_replicate {m : ℕ} (μ : RootedPartition m) :
    μ.tailComplement.parts + Multiset.replicate μ.tailCount μ.root = μ.base.parts := by
  rw [tailComplement_parts]
  exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp μ.tailCount_le_count)

/-- `moebiusInvolution` fixes any rooted partition whose root part is not squarefree. -/
theorem moebiusInvolution_of_not_squarefree {m : ℕ} {μ : RootedPartition m}
    (h : ¬Squarefree μ.root) : moebiusInvolution μ = μ := dite_eq_right h

/-- `moebiusInvolution` fixes any rooted partition with `root = 1` and `tailCount = 1`. -/
theorem moebiusInvolution_of_fixed {m : ℕ} {μ : RootedPartition m}
    (h : μ.root = 1 ∧ μ.tailCount = 1) : moebiusInvolution μ = μ := by
  by_cases hsq : Squarefree μ.root
  · rw [moebiusInvolution, dite_eq_left hsq, dite_eq_left h]
  · exact dite_eq_right hsq

/-- Branch specification of `moebiusInvolution` when `μ.root` is squarefree,
`¬(μ.root = 1 ∧ μ.tailCount = 1)`, and
`smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount`: divides `μ.root` by `μ.root.minFac`
and multiplies `μ.tailCount` by `μ.root.minFac` while preserving `μ.tailComplement.parts`. -/
theorem moebiusInvolution_case1_spec {m : ℕ} {μ : RootedPartition m}
    (hsq : Squarefree μ.root) (hnfix : ¬(μ.root = 1 ∧ μ.tailCount = 1))
    (hle : smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount) :
    (moebiusInvolution μ).root = μ.root / μ.root.minFac ∧
      (moebiusInvolution μ).tailCount = μ.tailCount * μ.root.minFac ∧
      (moebiusInvolution μ).tailComplement.parts = μ.tailComplement.parts ∧
      (moebiusInvolution μ).base.parts =
        μ.tailComplement.parts +
          Multiset.replicate (μ.tailCount * μ.root.minFac) (μ.root / μ.root.minFac) := by
  have hk2 := two_le_of_smallestPrimeParam_le μ.one_le_root μ.one_le_tailCount hnfix hle
  have hp : μ.root.minFac.Prime := Nat.minFac_prime (by omega)
  have hk1_pos := Nat.div_pos (Nat.le_of_dvd (by omega) μ.root.minFac_dvd) hp.pos
  rw [moebiusInvolution, dite_eq_left hsq, dite_eq_right hnfix, dite_eq_left hle]
  dsimp only
  refine ⟨by simp, by simp, ?_, ?_⟩
  · rw [cast_tailComplement_parts, tailComplement_prepend_replicateFirst_parts]
  · rw [cast_base_parts, prepend_base, Nat.Partition.add_parts, replicateFirst_base,
      Nat.Partition.replicateParts_parts_of_pos hk1_pos]

/-- Branch specification of `moebiusInvolution` when `μ.root` is squarefree and
`smallestPrimeParam μ.tailCount < smallestPrimeParam μ.root`: multiplies `μ.root` by
`μ.tailCount.minFac` and divides `μ.tailCount` by `μ.tailCount.minFac` while preserving
`μ.tailComplement.parts`. -/
theorem moebiusInvolution_case2_spec {m : ℕ} {μ : RootedPartition m}
    (hsq : Squarefree μ.root)
    (hlt : smallestPrimeParam μ.tailCount < smallestPrimeParam μ.root) :
    (moebiusInvolution μ).root = μ.root * μ.tailCount.minFac ∧
      (moebiusInvolution μ).tailCount = μ.tailCount / μ.tailCount.minFac ∧
      (moebiusInvolution μ).tailComplement.parts = μ.tailComplement.parts ∧
      (moebiusInvolution μ).base.parts =
        μ.tailComplement.parts +
          Multiset.replicate (μ.tailCount / μ.tailCount.minFac) (μ.root * μ.tailCount.minFac) := by
  have hm2 := two_le_of_smallestPrimeParam_lt μ.one_le_tailCount hlt
  have hnfix : ¬(μ.root = 1 ∧ μ.tailCount = 1) := by omega
  have hq : μ.tailCount.minFac.Prime := Nat.minFac_prime (by omega)
  have hk2_pos : 0 < μ.root * μ.tailCount.minFac := Nat.mul_pos μ.root_pos hq.pos
  rw [moebiusInvolution, dite_eq_left hsq, dite_eq_right hnfix, dite_eq_right (not_le_of_gt hlt)]
  dsimp only
  refine ⟨by simp, by simp, ?_, ?_⟩
  · rw [cast_tailComplement_parts, tailComplement_prepend_replicateFirst_parts]
  · rw [cast_base_parts, prepend_base, Nat.Partition.add_parts, replicateFirst_base,
      Nat.Partition.replicateParts_parts_of_pos hk2_pos]

/-- `moebiusInvolution` preserves membership in `squarefreeRooted m`. -/
theorem moebiusInvolution_mem_squarefreeRooted {m : ℕ} {μ : RootedPartition m}
    (h : μ ∈ squarefreeRooted m) : moebiusInvolution μ ∈ squarefreeRooted m := by
  rw [mem_squarefreeRooted] at h ⊢
  by_cases hnfix : μ.root = 1 ∧ μ.tailCount = 1
  · rwa [moebiusInvolution_of_fixed hnfix]
  · by_cases hle : smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount
    · rw [(moebiusInvolution_case1_spec h hnfix hle).1]
      exact h.squarefree_of_dvd (Nat.div_dvd_of_dvd μ.root.minFac_dvd)
    · have hlt := lt_of_not_ge hle
      rw [(moebiusInvolution_case2_spec h hlt).1]
      exact squarefree_mul_minFac_of_smallestPrimeParam_lt h μ.one_le_root
        (two_le_of_smallestPrimeParam_lt μ.one_le_tailCount hlt) hlt

/-- `moebiusInvolution` is an involution on `RootedPartition m`. -/
@[simp]
theorem moebiusInvolution_involutive {m : ℕ} (μ : RootedPartition m) :
    moebiusInvolution (moebiusInvolution μ) = μ := by
  by_cases hsq : Squarefree μ.root
  · by_cases hnfix : μ.root = 1 ∧ μ.tailCount = 1
    · rw [moebiusInvolution_of_fixed hnfix, moebiusInvolution_of_fixed hnfix]
    · have hsq_ν := mem_squarefreeRooted.mp
        (moebiusInvolution_mem_squarefreeRooted (mem_squarefreeRooted.mpr hsq))
      by_cases hle : smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount
      · obtain ⟨hr₁, ht₁, htc₁, _⟩ := moebiusInvolution_case1_spec hsq hnfix hle
        have hk2 := two_le_of_smallestPrimeParam_le μ.one_le_root μ.one_le_tailCount hnfix hle
        have hp : μ.root.minFac.Prime := Nat.minFac_prime (by omega)
        have hlt_ν : smallestPrimeParam (moebiusInvolution μ).tailCount <
            smallestPrimeParam (moebiusInvolution μ).root := by
          rw [ht₁, hr₁]
          exact smallestPrimeParam_mul_minFac_lt_div hsq hk2 μ.one_le_tailCount hle
        obtain ⟨hr₂, ht₂, _, hbp₂⟩ := moebiusInvolution_case2_spec hsq_ν hlt_ν
        have hm2_ν : 2 ≤ μ.tailCount * μ.root.minFac := by
          have := μ.one_le_tailCount; have := hp.two_le; nlinarith
        have hmin_ν : (μ.tailCount * μ.root.minFac).minFac = μ.root.minFac := by
          have hpar := smallestPrimeParam_mul_minFac_of_le hk2 μ.one_le_tailCount hle
          rw [smallestPrimeParam_of_two_le hm2_ν] at hpar; exact WithTop.coe_inj.mp hpar
        have hroot_eq : (moebiusInvolution (moebiusInvolution μ)).root = μ.root := by
          rw [hr₂, hr₁, ht₁, hmin_ν, Nat.div_mul_cancel μ.root.minFac_dvd]
        have htail_eq : (moebiusInvolution (moebiusInvolution μ)).tailCount = μ.tailCount := by
          rw [ht₂, ht₁, hmin_ν, Nat.mul_div_cancel _ hp.pos]
        refine ext_parts_tailCount ?_ hroot_eq htail_eq
        rw [hbp₂, htc₁, ← ht₂, ← hr₂, htail_eq, hroot_eq, tailComplement_parts_add_replicate]
      · have hlt := lt_of_not_ge hle
        obtain ⟨hr₂, ht₂, htc₂, _⟩ := moebiusInvolution_case2_spec hsq hlt
        have hm2 := two_le_of_smallestPrimeParam_lt μ.one_le_tailCount hlt
        have hq : μ.tailCount.minFac.Prime := Nat.minFac_prime (by omega)
        have hk2_prod : 2 ≤ μ.root * μ.tailCount.minFac := by
          have := μ.one_le_root; have := hq.two_le; nlinarith
        have hnfix_ν : ¬((moebiusInvolution μ).root = 1 ∧ (moebiusInvolution μ).tailCount = 1) := by
          rw [hr₂]; omega
        have hle_ν : smallestPrimeParam (moebiusInvolution μ).root ≤
            smallestPrimeParam (moebiusInvolution μ).tailCount := by
          rw [hr₂, ht₂]; exact smallestPrimeParam_mul_minFac_le_div μ.one_le_root hm2 hlt
        obtain ⟨hr₁, ht₁, _, hbp₁⟩ := moebiusInvolution_case1_spec hsq_ν hnfix_ν hle_ν
        have hmin_ν : (μ.root * μ.tailCount.minFac).minFac = μ.tailCount.minFac := by
          have hpar := smallestPrimeParam_mul_minFac_of_lt μ.one_le_root hm2 hlt
          rw [smallestPrimeParam_of_two_le hk2_prod] at hpar; exact WithTop.coe_inj.mp hpar
        have hroot_eq : (moebiusInvolution (moebiusInvolution μ)).root = μ.root := by
          rw [hr₁, hr₂, hmin_ν, Nat.mul_div_cancel _ hq.pos]
        have htail_eq : (moebiusInvolution (moebiusInvolution μ)).tailCount = μ.tailCount := by
          rw [ht₁, ht₂, hr₂, hmin_ν, Nat.div_mul_cancel μ.tailCount.minFac_dvd]
        refine ext_parts_tailCount ?_ hroot_eq htail_eq
        rw [hbp₁, htc₂, ← ht₁, ← hr₁, htail_eq, hroot_eq, tailComplement_parts_add_replicate]
  · rw [moebiusInvolution_of_not_squarefree hsq, moebiusInvolution_of_not_squarefree hsq]

private lemma rootedMoebiusSign_moebiusInvolution_of_not_fixed {m : ℕ} {μ : RootedPartition m}
    (hsq : Squarefree μ.root) (hnfix : ¬(μ.root = 1 ∧ μ.tailCount = 1)) :
    rootedMoebiusSign (moebiusInvolution μ) = -rootedMoebiusSign μ := by
  by_cases hle : smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount
  · rw [rootedMoebiusSign_def, rootedMoebiusSign_def,
      (moebiusInvolution_case1_spec hsq hnfix hle).1]
    exact moebius_div_minFac hsq
      (two_le_of_smallestPrimeParam_le μ.one_le_root μ.one_le_tailCount hnfix hle)
  · have hlt := lt_of_not_ge hle
    rw [rootedMoebiusSign_def, rootedMoebiusSign_def, (moebiusInvolution_case2_spec hsq hlt).1]
    exact moebius_mul_minFac_of_smallestPrimeParam_lt μ.one_le_root
      (two_le_of_smallestPrimeParam_lt μ.one_le_tailCount hlt) hlt

/-- For a squarefree-rooted partition `μ`, `moebiusInvolution μ = μ` holds if and only if
`μ.root = 1` and `μ.tailCount = 1` (i.e., `μ` ends with $\hat{1}$). -/
theorem moebiusInvolution_eq_self_iff_of_squarefree {m : ℕ} {μ : RootedPartition m}
    (h : Squarefree μ.root) :
    moebiusInvolution μ = μ ↔ μ.root = 1 ∧ μ.tailCount = 1 := by
  refine ⟨fun heq ↦ ?_, moebiusInvolution_of_fixed⟩
  by_contra hnfix
  have hflip := rootedMoebiusSign_moebiusInvolution_of_not_fixed h hnfix
  rw [heq] at hflip
  rcases rootedMoebiusSign_eq_one_or_neg_one_of_mem (mem_squarefreeRooted.mpr h) with hs | hs <;>
    omega

/-- `moebiusInvolution` reverses `rootedMoebiusSign` on every non-fixed element of
`squarefreeRooted m`. -/
theorem rootedMoebiusSign_moebiusInvolution_of_ne {m : ℕ} {μ : RootedPartition m}
    (h : μ ∈ squarefreeRooted m) (hne : moebiusInvolution μ ≠ μ) :
    rootedMoebiusSign (moebiusInvolution μ) = -rootedMoebiusSign μ :=
  rootedMoebiusSign_moebiusInvolution_of_not_fixed (mem_squarefreeRooted.mp h)
    fun hfix ↦ hne (moebiusInvolution_of_fixed hfix)

/-- Explicit bijection between unrooted partitions `n.Partition` and the fixed points of
`moebiusInvolution` in `squarefreeRooted (n + 1)`, obtained by adjoining a rooted $\hat{1}$ at the
right end of `p : n.Partition`. -/
def partitionEquivMoebiusFixedPoints (n : ℕ) :
    n.Partition ≃
      {μ : RootedPartition (n + 1) //
        μ ∈ squarefreeRooted (n + 1) ∧ moebiusInvolution μ = μ} where
  toFun p :=
    let μ : RootedPartition (n + 1) :=
      (prepend p (replicateFirst 1 1 Nat.one_pos Nat.one_pos)).cast (by omega)
    have hsq : Squarefree μ.root := by
      dsimp only [μ]; rw [cast_root, prepend_root, replicateFirst_root]; exact squarefree_one
    ⟨μ, mem_squarefreeRooted.mpr hsq,
      (moebiusInvolution_eq_self_iff_of_squarefree hsq).mpr (by simp [μ])⟩
  invFun μ :=
    have hfix := (moebiusInvolution_eq_self_iff_of_squarefree (mem_squarefreeRooted.mp μ.2.1)).mp
      μ.2.2
    Equiv.cast (congrArg Nat.Partition (by rw [hfix.1, hfix.2]; omega)) μ.1.tailComplement
  left_inv p := by
    dsimp only; apply Nat.Partition.ext
    rw [TauCeti.parts_equivCast (by simp), cast_tailComplement_parts,
      tailComplement_prepend_replicateFirst_parts]
  right_inv := by
    rintro ⟨μ, hmem, hfix_eq⟩; dsimp only
    obtain ⟨hroot1, htail1⟩ :=
      (moebiusInvolution_eq_self_iff_of_squarefree (mem_squarefreeRooted.mp hmem)).mp hfix_eq
    have hrep : Multiset.replicate 1 1 = Multiset.replicate μ.tailCount μ.root := by
      rw [htail1, hroot1]
    apply Subtype.ext
    refine ext_parts_tailCount ?_ (by simp [hroot1]) (by simp [htail1])
    rw [cast_base_parts, prepend_base, Nat.Partition.add_parts,
      TauCeti.parts_equivCast (by rw [hroot1, htail1]; omega),
      replicateFirst_base, Nat.Partition.replicateParts_parts_of_pos Nat.one_pos,
      hrep, tailComplement_parts_add_replicate]

@[simp] theorem partitionEquivMoebiusFixedPoints_apply_base_parts (n : ℕ) (p : n.Partition) :
    (partitionEquivMoebiusFixedPoints n p).1.base.parts = p.parts + {1} := by
  dsimp only [partitionEquivMoebiusFixedPoints, Equiv.coe_fn_mk]
  rw [cast_base_parts, prepend_base, Nat.Partition.add_parts, replicateFirst_base,
    Nat.Partition.replicateParts_parts_of_pos Nat.one_pos, Multiset.replicate_one]

@[simp] theorem partitionEquivMoebiusFixedPoints_apply_root (n : ℕ) (p : n.Partition) :
    (partitionEquivMoebiusFixedPoints n p).1.root = 1 := rfl

@[simp] theorem partitionEquivMoebiusFixedPoints_apply_rootIdx (n : ℕ) (p : n.Partition) :
    (partitionEquivMoebiusFixedPoints n p).1.rootIdx = p.parts.count 1 := by
  dsimp only [partitionEquivMoebiusFixedPoints, Equiv.coe_fn_mk]
  simp

@[simp] theorem partitionEquivMoebiusFixedPoints_apply_tailCount (n : ℕ) (p : n.Partition) :
    (partitionEquivMoebiusFixedPoints n p).1.tailCount = 1 := by
  rw [partitionEquivMoebiusFixedPoints]; simp

@[simp] theorem partitionEquivMoebiusFixedPoints_symm_apply_parts (n : ℕ)
    (μ : {μ : RootedPartition (n + 1) //
      μ ∈ squarefreeRooted (n + 1) ∧ moebiusInvolution μ = μ}) :
    ((partitionEquivMoebiusFixedPoints n).symm μ).parts = μ.1.tailComplement.parts := by
  dsimp only [partitionEquivMoebiusFixedPoints, Equiv.coe_fn_symm_mk]
  have hfix := (moebiusInvolution_eq_self_iff_of_squarefree (mem_squarefreeRooted.mp μ.2.1)).mp
    μ.2.2
  exact TauCeti.parts_equivCast (by rw [hfix.1, hfix.2]; omega) μ.1.tailComplement

/-! #### Worked Example on `RootedPartition 16` -/

/-- The rooted partition $(3, 3, 2, \hat{2}, 2, 2, 1, 1) \vdash 16$ (`root = 2`, `rootIdx = 1`,
`tailCount = 3`), satisfying `smallestPrimeParam root ≤ smallestPrimeParam tailCount`. -/
def exampleMoebiusRooted16 : RootedPartition 16 where
  base := { parts := ↑[3, 3, 2, 2, 2, 2, 1, 1], parts_pos := by decide, parts_sum := by decide }
  root := 2
  rootIdx := 1
  rootIdx_lt := by decide

@[simp] theorem exampleMoebiusRooted16_base_parts :
    exampleMoebiusRooted16.base.parts = ([3, 3, 2, 2, 2, 2, 1, 1] : List ℕ) := rfl

@[simp] theorem exampleMoebiusRooted16_root : exampleMoebiusRooted16.root = 2 := rfl

@[simp] theorem exampleMoebiusRooted16_rootIdx : exampleMoebiusRooted16.rootIdx = 1 := rfl

/-- The partner rooted partition $(3, 3, 2, 1, 1, \hat{1}, 1, 1, 1, 1, 1) \vdash 16$ (`root = 1`,
`rootIdx = 2`, `tailCount = 6`), satisfying
`smallestPrimeParam tailCount < smallestPrimeParam root`. -/
def exampleMoebiusPartner16 : RootedPartition 16 where
  base :=
    { parts := ↑[3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], parts_pos := by decide, parts_sum := by decide }
  root := 1
  rootIdx := 2
  rootIdx_lt := by decide

@[simp] theorem exampleMoebiusPartner16_base_parts :
    exampleMoebiusPartner16.base.parts = ([3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1] : List ℕ) := rfl

@[simp] theorem exampleMoebiusPartner16_root : exampleMoebiusPartner16.root = 1 := rfl

@[simp] theorem exampleMoebiusPartner16_rootIdx : exampleMoebiusPartner16.rootIdx = 2 := rfl

/-- Applying `moebiusInvolution` to $(3, 3, 2, \hat{2}, 2, 2, 1, 1)$ produces
$(3, 3, 2, 1, 1, \hat{1}, 1, 1, 1, 1, 1)$. -/
theorem moebiusInvolution_exampleMoebiusRooted16 :
    moebiusInvolution exampleMoebiusRooted16 = exampleMoebiusPartner16 := by
  have hsq : Squarefree exampleMoebiusRooted16.root :=
    exampleMoebiusRooted16_root ▸ Nat.prime_two.squarefree
  have hnfix : ¬(exampleMoebiusRooted16.root = 1 ∧ exampleMoebiusRooted16.tailCount = 1) := by simp
  have htail : exampleMoebiusRooted16.tailCount = 3 := by
    rw [tailCount_def, exampleMoebiusRooted16_base_parts, exampleMoebiusRooted16_root,
      exampleMoebiusRooted16_rootIdx]; decide
  have hle : smallestPrimeParam exampleMoebiusRooted16.root ≤
      smallestPrimeParam exampleMoebiusRooted16.tailCount := by
    rw [exampleMoebiusRooted16_root, htail, smallestPrimeParam_of_two_le (by decide),
      smallestPrimeParam_of_two_le (by decide), Nat.prime_two.minFac_eq,
      Nat.prime_three.minFac_eq]
    exact WithTop.coe_le_coe.mpr (by decide)
  have htail_p : exampleMoebiusPartner16.tailCount = 6 := by
    rw [tailCount_def, exampleMoebiusPartner16_base_parts, exampleMoebiusPartner16_root,
      exampleMoebiusPartner16_rootIdx]; decide
  obtain ⟨hr₁, ht₁, _, hbp₁⟩ := moebiusInvolution_case1_spec hsq hnfix hle
  refine ext_parts_tailCount ?_ ?_ ?_
  · rw [hbp₁, tailComplement_parts, exampleMoebiusRooted16_base_parts, htail,
      exampleMoebiusRooted16_root, Nat.prime_two.minFac_eq, exampleMoebiusPartner16_base_parts]
    decide
  · rw [hr₁, exampleMoebiusRooted16_root, Nat.prime_two.minFac_eq, exampleMoebiusPartner16_root]
  · rw [ht₁, htail, exampleMoebiusRooted16_root, Nat.prime_two.minFac_eq, htail_p]

/-- Applying `moebiusInvolution` to $(3, 3, 2, 1, 1, \hat{1}, 1, 1, 1, 1, 1)$ recovers
$(3, 3, 2, \hat{2}, 2, 2, 1, 1)$. -/
theorem moebiusInvolution_exampleMoebiusPartner16 :
    moebiusInvolution exampleMoebiusPartner16 = exampleMoebiusRooted16 := by
  rw [← moebiusInvolution_exampleMoebiusRooted16, moebiusInvolution_involutive]

end RootedPartition

/-- **Third Merca–Schmidt Identity**: for every $n \ge 0$,
$p(n) = \sum_{k=1}^{n+1} S_k(n+1)\,\mu(k)$. -/
theorem card_partition_eq_sum_partCountSum_mul_moebius (n : ℕ) :
    (Fintype.card n.Partition : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n + 1),
        (Nat.Partition.partCountSum k (n + 1) : ℤ) * ArithmeticFunction.moebius k := by
  rw [← RootedPartition.sum_rootedMoebiusSign_squarefreeRooted (n + 1),
    Finset.sum_eq_card_fixedPoints_of_signReversing
      (RootedPartition.squarefreeRooted (n + 1))
      RootedPartition.rootedMoebiusSign RootedPartition.moebiusInvolution
      (fun _ hμ ↦ RootedPartition.moebiusInvolution_mem_squarefreeRooted hμ)
      (fun μ _ ↦ RootedPartition.moebiusInvolution_involutive μ)
      (fun μ hμ hfix ↦ by
        have hsq := RootedPartition.mem_squarefreeRooted.mp hμ
        simp [((RootedPartition.moebiusInvolution_eq_self_iff_of_squarefree hsq).mp hfix).1])
      (fun _ hμ hne ↦ RootedPartition.rootedMoebiusSign_moebiusInvolution_of_ne hμ hne)]
  refine congrArg Nat.cast ?_
  rw [← Finset.card_univ]
  refine Finset.card_bij
    (fun p _ ↦ (RootedPartition.partitionEquivMoebiusFixedPoints n p).1) ?_ ?_ ?_
  · intro p _; rw [Finset.mem_filter]
    exact (RootedPartition.partitionEquivMoebiusFixedPoints n p).2
  · exact fun _ _ _ _ h ↦
      (RootedPartition.partitionEquivMoebiusFixedPoints n).injective (Subtype.ext h)
  · intro μ hμ; rw [Finset.mem_filter] at hμ
    exact ⟨(RootedPartition.partitionEquivMoebiusFixedPoints n).symm ⟨μ, hμ⟩,
      Finset.mem_univ _, congrArg Subtype.val
        ((RootedPartition.partitionEquivMoebiusFixedPoints n).apply_symm_apply ⟨μ, hμ⟩)⟩

/-! ### Section 3: Second Möbius Identity and Shifted Fixed-Point-Free Involution -/

namespace RootedPartition

/-- The signed disjoint-union finset
$\mathcal{Q}(n) = \mathcal{P}(n) \uplus \{\mu \in \mathrm{RootedPartition}(n + 2) \mid
(\forall x \in \mu, 2 \le x) \wedge \mathrm{Squarefree}(\mathrm{root}(\mu))\}$. -/
def shiftedMoebiusSet (n : ℕ) : Finset (n.Partition ⊕ RootedPartition (n + 2)) :=
  Finset.univ.disjSum
    (Finset.univ.filter fun μ : RootedPartition (n + 2) ↦
      (∀ x ∈ μ.base.parts, 2 ≤ x) ∧ Squarefree μ.root)

/-- Definitional unfolding of `RootedPartition.shiftedMoebiusSet`. -/
theorem shiftedMoebiusSet_def (n : ℕ) :
    shiftedMoebiusSet n =
      Finset.univ.disjSum
        (Finset.univ.filter fun μ : RootedPartition (n + 2) ↦
          (∀ x ∈ μ.base.parts, 2 ≤ x) ∧ Squarefree μ.root) := rfl

@[simp, grind .]
theorem inl_mem_shiftedMoebiusSet {n : ℕ} (p : n.Partition) :
    Sum.inl p ∈ shiftedMoebiusSet n := by simp [shiftedMoebiusSet_def]

@[simp, grind =]
theorem inr_mem_shiftedMoebiusSet {n : ℕ} {μ : RootedPartition (n + 2)} :
    Sum.inr μ ∈ shiftedMoebiusSet n ↔ (∀ x ∈ μ.base.parts, 2 ≤ x) ∧ Squarefree μ.root := by
  simp [shiftedMoebiusSet_def]

/-- Sign function on `n.Partition ⊕ RootedPartition (n + 2)`, assigning `+1` to unrooted partitions
in $\mathcal{P}(n)$ and $\mu(\mathrm{root}(\lambda))$ to rooted partitions of $n + 2$. -/
def shiftedMoebiusSign {n : ℕ} : n.Partition ⊕ RootedPartition (n + 2) → ℤ
  | Sum.inl _ => 1
  | Sum.inr μ => ArithmeticFunction.moebius μ.root

@[simp] theorem shiftedMoebiusSign_inl {n : ℕ} (p : n.Partition) :
    shiftedMoebiusSign (Sum.inl p : n.Partition ⊕ RootedPartition (n + 2)) = 1 := rfl

@[simp] theorem shiftedMoebiusSign_inr {n : ℕ} (μ : RootedPartition (n + 2)) :
    shiftedMoebiusSign (Sum.inr μ : n.Partition ⊕ RootedPartition (n + 2)) =
      ArithmeticFunction.moebius μ.root := rfl

private lemma restrictedSquarefree_eq_biUnion (n : ℕ) :
    (Finset.univ.filter fun μ : RootedPartition (n + 2) ↦
        (∀ x ∈ μ.base.parts, 2 ≤ x) ∧ Squarefree μ.root) =
      ((Finset.Icc 2 (n + 2)).filter Squarefree).biUnion fun k ↦
        restrictedRootedAt 2 k (n + 2) := by
  ext μ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc,
    mem_restrictedRootedAt]
  exact ⟨fun ⟨hge2, hsq⟩ ↦
      ⟨μ.root, ⟨⟨hge2 μ.root μ.root_mem_parts, μ.root_le⟩, hsq⟩, rfl, hge2⟩,
    fun ⟨_, ⟨_, hsq⟩, hk, hge2⟩ ↦ ⟨hge2, hk ▸ hsq⟩⟩

/-- Summing `shiftedMoebiusSign` over `shiftedMoebiusSet n` produces
$p(n) + \sum_{k=2}^{n+2} \mu(k)\,S_k^{\ge 2}(n + 2)$. -/
theorem sum_shiftedMoebiusSign_eq (n : ℕ) :
    ∑ x ∈ shiftedMoebiusSet n, shiftedMoebiusSign x =
      (Fintype.card n.Partition : ℤ) +
        ∑ k ∈ Finset.Icc 2 (n + 2),
          ArithmeticFunction.moebius k *
            (Nat.Partition.restrictedPartCountSum 2 k (n + 2) : ℤ) := by
  rw [shiftedMoebiusSet_def, Finset.sum_disjSum]
  congr 1
  · simp
  · rw [restrictedSquarefree_eq_biUnion,
      Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_restrictedRootedAt hne, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hsq : Squarefree k
    · rw [ite_eq_left hsq, Finset.sum_congr rfl fun μ hμ ↦ by
        rw [shiftedMoebiusSign_inr, (mem_restrictedRootedAt.mp hμ).1]]
      rw [Finset.sum_const, card_restrictedRootedAt, nsmul_eq_mul, mul_comm]
    · rw [ite_eq_right hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, zero_mul]

/-! #### Proof-Sketch Boundary Witness (`n = 1`) -/

/-- The single-part rooted partition $(\hat{3}) \in \mathcal{S}_3^{\ge 2}(3)$ (`root = 3`,
`rootIdx = 0`, `tailCount = 1`), whose prime root satisfies
`smallestPrimeParam root ≤ smallestPrimeParam tailCount`. -/
def threeRootedSingle : RootedPartition 3 :=
  (replicateFirst 1 3 Nat.one_pos (by decide)).cast (by decide)

/-- Definitional unfolding of `RootedPartition.threeRootedSingle`. -/
theorem threeRootedSingle_def :
    threeRootedSingle = (replicateFirst 1 3 Nat.one_pos (by decide)).cast (by decide) := rfl

@[simp] theorem threeRootedSingle_base_parts : threeRootedSingle.base.parts = {3} := by
  rw [threeRootedSingle_def, cast_base_parts, replicateFirst_base,
    Nat.Partition.replicateParts_parts_of_pos (by decide), Multiset.replicate_one]

@[simp] theorem threeRootedSingle_root : threeRootedSingle.root = 3 := rfl

@[simp] theorem threeRootedSingle_rootIdx : threeRootedSingle.rootIdx = 0 := rfl

@[simp] theorem threeRootedSingle_tailCount : threeRootedSingle.tailCount = 1 := by
  simp [threeRootedSingle_def]

/-- `threeRootedSingle` belongs to the right summand of `shiftedMoebiusSet 1`. -/
theorem threeRootedSingle_mem_shiftedMoebiusSet :
    (Sum.inr threeRootedSingle : Nat.Partition 1 ⊕ RootedPartition 3) ∈ shiftedMoebiusSet 1 := by
  rw [inr_mem_shiftedMoebiusSet]
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [threeRootedSingle_base_parts, Multiset.mem_singleton] at hx; omega
  · rw [threeRootedSingle_root]; exact Nat.prime_three.squarefree

/-- Applying `moebiusInvolution` directly to `threeRootedSingle` divides the prime root `3` by
itself, producing root `1`. -/
theorem moebiusInvolution_threeRootedSingle_root :
    (moebiusInvolution threeRootedSingle).root = 1 := by
  have hsq : Squarefree threeRootedSingle.root := by
    rw [threeRootedSingle_root]; exact Nat.prime_three.squarefree
  have hnfix : ¬(threeRootedSingle.root = 1 ∧ threeRootedSingle.tailCount = 1) := by simp
  have hle : smallestPrimeParam threeRootedSingle.root ≤
      smallestPrimeParam threeRootedSingle.tailCount := by
    rw [threeRootedSingle_tailCount, smallestPrimeParam_one]; exact le_top
  rw [(moebiusInvolution_case1_spec hsq hnfix hle).1, threeRootedSingle_root,
    Nat.prime_three.minFac_eq]

/-- The underlying partition of `moebiusInvolution threeRootedSingle` has smallest part `1`. -/
theorem moebiusInvolution_threeRootedSingle_smallestPart :
    (moebiusInvolution threeRootedSingle).base.smallestPart = 1 := by
  rw [Nat.Partition.smallestPart_eq_iff Nat.one_pos]
  refine ⟨?_, fun _ ha ↦ (moebiusInvolution threeRootedSingle).base.parts_pos ha⟩
  rw [← moebiusInvolution_threeRootedSingle_root]
  exact (moebiusInvolution threeRootedSingle).root_mem_parts

/-- `Sum.inr (moebiusInvolution threeRootedSingle)` lies outside `shiftedMoebiusSet 1` because its
smallest part is `1 < 2`. -/
theorem moebiusInvolution_threeRootedSingle_notMem :
    (Sum.inr (moebiusInvolution threeRootedSingle) : Nat.Partition 1 ⊕ RootedPartition 3) ∉
      shiftedMoebiusSet 1 := by
  rw [inr_mem_shiftedMoebiusSet]
  rintro ⟨hge2, _⟩
  have h2le := hge2 _ (moebiusInvolution threeRootedSingle).root_mem_parts
  rw [moebiusInvolution_threeRootedSingle_root] at h2le; omega

/-! #### Complete Fixed-Point-Free Involution on `shiftedMoebiusSet` -/

/-- Complete fixed-point-free sign-reversing involution on
$\mathcal{Q}(n) = \mathcal{P}(n) \uplus \bigsqcup_{k\text{ squarefree}}
\mathcal{S}_k^{\ge 2}(n + 2)$:
- maps `Sum.inl p` ($p = \mu \oplus 1^o$) to
  `Sum.inr (μ ⊕ (q̂, q^{m/q - 1}))` where $m = o + 2$ and $q = \mathrm{minFac}(m)$;
- fixes `Sum.inr μ` outside $\mathcal{Q}(n)$;
- on prime-root Case 1 elements of $\mathcal{S}_k^{\ge 2}(n + 2)$ (`smallestPrimeParam μ.root ≤
  smallestPrimeParam μ.tailCount ∧ μ.root.Prime`), strips two ones and unroots back to
  `Sum.inl (μ.tailComplement ⊕ 1^{m k - 2})`;
- on all remaining elements of $\mathcal{S}_k^{\ge 2}(n + 2)$, applies `moebiusInvolution`. -/
def shiftedMoebiusInvolution (n : ℕ) :
    n.Partition ⊕ RootedPartition (n + 2) → n.Partition ⊕ RootedPartition (n + 2)
  | Sum.inl p =>
    let μRest := p.upperPartition 2
    let o := p.parts.count 1
    let m := o + 2
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    Sum.inr <|
      (prepend μRest
        (replicateFirst (m / q) q
          (Nat.div_pos (Nat.le_of_dvd (by omega) m.minFac_dvd) hq.pos) hq.pos)).cast
        (by
          dsimp only [m, q, o]
          rw [Nat.div_mul_cancel (p.parts.count 1 + 2).minFac_dvd, ← add_assoc,
            sum_filter_two_le_add_count_one p])
  | Sum.inr μ =>
    if hmem : (∀ x ∈ μ.base.parts, 2 ≤ x) ∧ Squarefree μ.root then
      if smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount ∧ μ.root.Prime then
        Sum.inl <|
          Equiv.cast (congrArg Nat.Partition (by
            have hk2 : 2 ≤ μ.root := hmem.1 μ.root μ.root_mem_parts
            have h2le : 2 ≤ μ.tailCount * μ.root := by have := μ.one_le_tailCount; nlinarith
            have hle_n := μ.tailCount_mul_root_le; omega))
            (μ.tailComplement.add
              (Nat.Partition.replicateParts (μ.tailCount * μ.root - 2) 1))
      else
        Sum.inr (moebiusInvolution μ)
    else
      Sum.inr μ

/-- Definitional formula for `shiftedMoebiusInvolution` on an unrooted partition `Sum.inl p`. -/
theorem shiftedMoebiusInvolution_inl_def (n : ℕ) (p : n.Partition) :
    shiftedMoebiusInvolution n (Sum.inl p) =
      Sum.inr ((prepend (p.upperPartition 2)
        (replicateFirst ((p.parts.count 1 + 2) / (p.parts.count 1 + 2).minFac)
          (p.parts.count 1 + 2).minFac
          (Nat.div_pos (Nat.le_of_dvd (by omega) (p.parts.count 1 + 2).minFac_dvd)
            (Nat.minFac_prime (by omega)).pos)
          (Nat.minFac_prime (by omega)).pos)).cast
        (by
          rw [Nat.div_mul_cancel (p.parts.count 1 + 2).minFac_dvd, ← add_assoc,
            sum_filter_two_le_add_count_one p])) := rfl

/-- Definitional formula for `shiftedMoebiusInvolution` on a rooted partition `Sum.inr μ`. -/
theorem shiftedMoebiusInvolution_inr_def (n : ℕ) (μ : RootedPartition (n + 2)) :
    shiftedMoebiusInvolution n (Sum.inr μ) =
      if hmem : (∀ x ∈ μ.base.parts, 2 ≤ x) ∧ Squarefree μ.root then
        if smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount ∧ μ.root.Prime then
          Sum.inl (Equiv.cast (congrArg Nat.Partition (by
            have hk2 : 2 ≤ μ.root := hmem.1 μ.root μ.root_mem_parts
            have h2le : 2 ≤ μ.tailCount * μ.root := by have := μ.one_le_tailCount; nlinarith
            have hle_n := μ.tailCount_mul_root_le; omega))
            (μ.tailComplement.add
              (Nat.Partition.replicateParts (μ.tailCount * μ.root - 2) 1)))
        else
          Sum.inr (moebiusInvolution μ)
      else
        Sum.inr μ := rfl

/-- `shiftedMoebiusInvolution` fixes `Sum.inr μ` whenever `μ` either has a part `< 2` or has a
non-squarefree root. -/
theorem shiftedMoebiusInvolution_inr_of_not_mem {n : ℕ} {μ : RootedPartition (n + 2)}
    (hnot : ¬((∀ x ∈ μ.base.parts, 2 ≤ x) ∧ Squarefree μ.root)) :
    shiftedMoebiusInvolution n (Sum.inr μ) = Sum.inr μ := by
  rw [shiftedMoebiusInvolution, dite_eq_right hnot]

/-- On `Sum.inr μ` with all parts at least `2`, prime root `μ.root`, and
`smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount`, `shiftedMoebiusInvolution` returns
`Sum.inl p` where `p : n.Partition` adjoins `μ.tailCount * μ.root - 2` ones to
`μ.tailComplement`. -/
theorem shiftedMoebiusInvolution_inr_of_prime_case1 {n : ℕ} {μ : RootedPartition (n + 2)}
    (hmem : (∀ x ∈ μ.base.parts, 2 ≤ x) ∧ Squarefree μ.root)
    (hcp : smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount ∧ μ.root.Prime) :
    ∃ p : n.Partition,
      shiftedMoebiusInvolution n (Sum.inr μ) = Sum.inl p ∧
        p.parts = μ.tailComplement.parts + Multiset.replicate (μ.tailCount * μ.root - 2) 1 := by
  rw [shiftedMoebiusInvolution, dite_eq_left hmem, ite_eq_left hcp]
  refine ⟨_, rfl, ?_⟩
  rw [TauCeti.parts_equivCast (by
      have hk2 : 2 ≤ μ.root := hmem.1 μ.root μ.root_mem_parts
      have h2le : 2 ≤ μ.tailCount * μ.root := by have := μ.one_le_tailCount; nlinarith
      have hle_n := μ.tailCount_mul_root_le; omega),
    Nat.Partition.add_parts, Nat.Partition.replicateParts_parts_of_pos Nat.one_pos]

/-- On `Sum.inr μ` with all parts at least `2` and squarefree root `μ.root` outside the prime-root
branch `smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount ∧ μ.root.Prime`,
`shiftedMoebiusInvolution` applies `moebiusInvolution` in the right summand. -/
theorem shiftedMoebiusInvolution_inr_of_not_prime_case1 {n : ℕ}
    {μ : RootedPartition (n + 2)}
    (hmem : (∀ x ∈ μ.base.parts, 2 ≤ x) ∧ Squarefree μ.root)
    (hncp : ¬(smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount ∧
      μ.root.Prime)) :
    shiftedMoebiusInvolution n (Sum.inr μ) = Sum.inr (moebiusInvolution μ) := by
  rw [shiftedMoebiusInvolution, dite_eq_left hmem, ite_eq_right hncp]

/-- On an unrooted partition `Sum.inl p`, `shiftedMoebiusInvolution` produces `Sum.inr ν` where `ν`
is obtained from `p.upperPartition 2` by prepending `(p.parts.count 1 + 2) / q` copies of the
smallest prime factor `q = (p.parts.count 1 + 2).minFac` with the first copy rooted, landing in the
prime-root branch of `shiftedMoebiusSet n`. -/
theorem shiftedMoebiusInvolution_inl_spec {n : ℕ} (p : n.Partition) :
    ∃ ν : RootedPartition (n + 2),
      shiftedMoebiusInvolution n (Sum.inl p) = Sum.inr ν ∧
        ν.root = (p.parts.count 1 + 2).minFac ∧
        ν.tailCount = (p.parts.count 1 + 2) / (p.parts.count 1 + 2).minFac ∧
        ν.tailComplement.parts = (p.upperPartition 2).parts ∧
        ((∀ x ∈ ν.base.parts, 2 ≤ x) ∧ Squarefree ν.root) ∧
        (smallestPrimeParam ν.root ≤ smallestPrimeParam ν.tailCount ∧ ν.root.Prime) := by
  have hq : (p.parts.count 1 + 2).minFac.Prime := Nat.minFac_prime (by omega)
  have hdiv_pos := Nat.div_pos (Nat.le_of_dvd (by omega) (p.parts.count 1 + 2).minFac_dvd) hq.pos
  rw [shiftedMoebiusInvolution]
  refine ⟨_, rfl, by simp, by simp, ?_, ?_, ?_⟩
  · rw [cast_tailComplement_parts, tailComplement_prepend_replicateFirst_parts]
  · refine ⟨fun x hx ↦ ?_, by simp [hq.squarefree]⟩
    rw [cast_base_parts, mem_prepend_parts, mem_replicateFirst_parts] at hx
    exact hx.elim (Nat.Partition.forall_ge_mem_upperPartition 2 p x) fun h ↦ h ▸ hq.two_le
  · refine ⟨?_, by simp [hq]⟩
    simp only [cast_root, prepend_root, replicateFirst_root, cast_tailCount, prepend_tailCount,
      replicateFirst_tailCount]
    rw [smallestPrimeParam_of_two_le hq.two_le, hq.minFac_eq,
      coe_le_smallestPrimeParam_iff hdiv_pos]
    exact fun _ hr hrdvd ↦ Nat.minFac_le_of_dvd hr.two_le
      (hrdvd.trans (Nat.div_dvd_of_dvd (p.parts.count 1 + 2).minFac_dvd))

private lemma moebiusInvolution_ge_two_and_not_prime_case1 {n : ℕ} {μ : RootedPartition (n + 2)}
    (hge2 : ∀ x ∈ μ.base.parts, 2 ≤ x) (hsq : Squarefree μ.root)
    (hnot : ¬(smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount ∧
      μ.root.Prime)) :
    (∀ x ∈ (moebiusInvolution μ).base.parts, 2 ≤ x) ∧
      Squarefree (moebiusInvolution μ).root ∧
      ¬(smallestPrimeParam (moebiusInvolution μ).root ≤
        smallestPrimeParam (moebiusInvolution μ).tailCount ∧
        (moebiusInvolution μ).root.Prime) := by
  have hk2 : 2 ≤ μ.root := hge2 μ.root μ.root_mem_parts
  have hnfix : ¬(μ.root = 1 ∧ μ.tailCount = 1) := by omega
  have hsq' :=
    mem_squarefreeRooted.mp (moebiusInvolution_mem_squarefreeRooted (mem_squarefreeRooted.mpr hsq))
  by_cases hle : smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount
  · obtain ⟨hr₁, ht₁, _, hbp₁⟩ := moebiusInvolution_case1_spec hsq hnfix hle
    have hnprime : ¬μ.root.Prime := fun hp ↦ hnot ⟨hle, hp⟩
    have hp : μ.root.minFac.Prime := Nat.minFac_prime (by omega)
    have hdiv_ge2 : 2 ≤ μ.root / μ.root.minFac := by
      have hdiv_pos := Nat.div_pos (Nat.le_of_dvd (by omega) μ.root.minFac_dvd) hp.pos
      by_contra hlt2
      have hdiv1 : μ.root / μ.root.minFac = 1 := by omega
      have hmul := Nat.mul_div_cancel' μ.root.minFac_dvd
      rw [hdiv1, mul_one] at hmul; exact hnprime (hmul.symm ▸ hp)
    refine ⟨fun x hx ↦ ?_, hsq', fun ⟨hle', _⟩ ↦ ?_⟩
    · rw [hbp₁, Multiset.mem_add] at hx
      exact hx.elim (forall_ge_mem_tailComplement hge2 x) fun h ↦
        (Multiset.mem_replicate.mp h).2 ▸ hdiv_ge2
    · rw [hr₁, ht₁] at hle'
      exact (not_le_of_gt (smallestPrimeParam_mul_minFac_lt_div hsq hk2
        μ.one_le_tailCount hle)) hle'
  · have hlt := lt_of_not_ge hle
    obtain ⟨hr₂, _, _, hbp₂⟩ := moebiusInvolution_case2_spec hsq hlt
    have hm2 := two_le_of_smallestPrimeParam_lt μ.one_le_tailCount hlt
    have hq : μ.tailCount.minFac.Prime := Nat.minFac_prime (by omega)
    have hmul_ge2 : 2 ≤ μ.root * μ.tailCount.minFac := by have := hq.two_le; nlinarith
    refine ⟨fun x hx ↦ ?_, hsq', fun ⟨_, hprime'⟩ ↦ ?_⟩
    · rw [hbp₂, Multiset.mem_add] at hx
      exact hx.elim (forall_ge_mem_tailComplement hge2 x) fun h ↦
        (Multiset.mem_replicate.mp h).2 ▸ hmul_ge2
    · rw [hr₂] at hprime'
      have hq2 := hq.two_le; exact Nat.not_prime_mul (by omega) (by omega) hprime'

/-- `shiftedMoebiusInvolution n` preserves `shiftedMoebiusSet n`. -/
theorem shiftedMoebiusInvolution_mem {n : ℕ} {x : n.Partition ⊕ RootedPartition (n + 2)}
    (hx : x ∈ shiftedMoebiusSet n) : shiftedMoebiusInvolution n x ∈ shiftedMoebiusSet n := by
  rcases x with p | μ
  · obtain ⟨_, heq, _, _, _, hmem, _⟩ := shiftedMoebiusInvolution_inl_spec p
    rw [heq, inr_mem_shiftedMoebiusSet]; exact hmem
  · have hmem := inr_mem_shiftedMoebiusSet.mp hx
    by_cases hcp : smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount ∧
        μ.root.Prime
    · obtain ⟨p, heq, _⟩ := shiftedMoebiusInvolution_inr_of_prime_case1 hmem hcp
      rw [heq]; exact inl_mem_shiftedMoebiusSet p
    · rw [shiftedMoebiusInvolution_inr_of_not_prime_case1 hmem hcp, inr_mem_shiftedMoebiusSet]
      have hprops := moebiusInvolution_ge_two_and_not_prime_case1 hmem.1 hmem.2 hcp
      exact ⟨hprops.1, hprops.2.1⟩

/-- `shiftedMoebiusInvolution n` is an involution on `n.Partition ⊕ RootedPartition (n + 2)`. -/
@[simp]
theorem shiftedMoebiusInvolution_involutive {n : ℕ}
    (x : n.Partition ⊕ RootedPartition (n + 2)) :
    shiftedMoebiusInvolution n (shiftedMoebiusInvolution n x) = x := by
  rcases x with p | μ
  · obtain ⟨_, heq₁, hroot, htail, htc, hmem, hcp⟩ := shiftedMoebiusInvolution_inl_spec p
    obtain ⟨_, heq₂, hparts⟩ := shiftedMoebiusInvolution_inr_of_prime_case1 hmem hcp
    rw [heq₁, heq₂, Sum.inl.injEq]; apply Nat.Partition.ext
    rw [hparts, htc, htail, hroot, Nat.div_mul_cancel (p.parts.count 1 + 2).minFac_dvd,
      Nat.add_sub_cancel]
    have hlow : (p.lowerPartition 2).parts = Multiset.replicate (p.parts.count 1) 1 := by
      ext a
      rw [Nat.Partition.lowerPartition_parts, Multiset.count_filter, Multiset.count_replicate]
      by_cases ha1 : a = 1
      · subst ha1; simp
      · rw [ite_eq_right (Ne.symm ha1)]
        split_ifs with hlt
        · have ha0 : a = 0 := by omega
          subst ha0; exact p.count_parts_zero
        · rfl
    rw [← hlow, p.upper_parts_add_lower_parts 2]
  · by_cases hmem : (∀ y ∈ μ.base.parts, 2 ≤ y) ∧ Squarefree μ.root
    · by_cases hcp : smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount ∧
          μ.root.Prime
      · obtain ⟨qPart, heq₁, hparts⟩ := shiftedMoebiusInvolution_inr_of_prime_case1 hmem hcp
        obtain ⟨ν, heq₂, hroot_ν, htail_ν, htc_ν, _, _⟩ :=
          shiftedMoebiusInvolution_inl_spec qPart
        rw [heq₁, heq₂, Sum.inr.injEq]
        have hk2 : 2 ≤ μ.root := hmem.1 μ.root μ.root_mem_parts
        have h2le_prod : 2 ≤ μ.tailCount * μ.root := by have := μ.one_le_tailCount; nlinarith
        have htc_ge2 := forall_ge_mem_tailComplement hmem.1
        have htc_cnt1 : μ.tailComplement.parts.count 1 = 0 :=
          Multiset.count_eq_zero.mpr fun h1 ↦ by have := htc_ge2 1 h1; omega
        have hcnt1 : qPart.parts.count 1 = μ.tailCount * μ.root - 2 := by
          rw [hparts, Multiset.count_add, htc_cnt1, zero_add, Multiset.count_replicate_self]
        have hm_eq : qPart.parts.count 1 + 2 = μ.tailCount * μ.root := by omega
        have hmin_eq : (qPart.parts.count 1 + 2).minFac = μ.root := by
          have hpar := smallestPrimeParam_mul_minFac_of_le hk2 μ.one_le_tailCount hcp.1
          rw [hcp.2.minFac_eq, ← hm_eq, smallestPrimeParam_of_two_le (by omega)] at hpar
          exact WithTop.coe_inj.mp hpar
        have hup_parts : (qPart.upperPartition 2).parts = μ.tailComplement.parts := by
          rw [Nat.Partition.upperPartition_parts, hparts, Multiset.filter_add,
            Multiset.filter_eq_self.mpr htc_ge2,
            Multiset.filter_eq_nil.mpr (fun y hy ↦ by rw [Multiset.mem_replicate] at hy; omega),
            add_zero]
        have hroot_eq : ν.root = μ.root := by rw [hroot_ν, hmin_eq]
        have htail_eq : ν.tailCount = μ.tailCount := by
          rw [htail_ν, hmin_eq, hm_eq, Nat.mul_div_cancel _ hcp.2.pos]
        refine ext_parts_tailCount ?_ hroot_eq htail_eq
        rw [← tailComplement_parts_add_replicate ν, htc_ν, hup_parts, htail_eq, hroot_eq,
          tailComplement_parts_add_replicate]
      · have hprops := moebiusInvolution_ge_two_and_not_prime_case1 hmem.1 hmem.2 hcp
        rw [shiftedMoebiusInvolution_inr_of_not_prime_case1 hmem hcp,
          shiftedMoebiusInvolution_inr_of_not_prime_case1 ⟨hprops.1, hprops.2.1⟩ hprops.2.2,
          moebiusInvolution_involutive]
    · rw [shiftedMoebiusInvolution_inr_of_not_mem hmem,
        shiftedMoebiusInvolution_inr_of_not_mem hmem]

/-- `shiftedMoebiusInvolution n` has no fixed points in `shiftedMoebiusSet n`. -/
theorem shiftedMoebiusInvolution_ne_self {n : ℕ} {x : n.Partition ⊕ RootedPartition (n + 2)}
    (hx : x ∈ shiftedMoebiusSet n) : shiftedMoebiusInvolution n x ≠ x := by
  rcases x with p | μ
  · obtain ⟨_, heq, _⟩ := shiftedMoebiusInvolution_inl_spec p
    rw [heq]; exact Sum.inr_ne_inl
  · have hmem := inr_mem_shiftedMoebiusSet.mp hx
    by_cases hcp : smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount ∧
        μ.root.Prime
    · obtain ⟨_, heq, _⟩ := shiftedMoebiusInvolution_inr_of_prime_case1 hmem hcp
      rw [heq]; exact Sum.inl_ne_inr
    · rw [shiftedMoebiusInvolution_inr_of_not_prime_case1 hmem hcp, ne_eq, Sum.inr.injEq,
        moebiusInvolution_eq_self_iff_of_squarefree hmem.2]
      have hk2 : 2 ≤ μ.root := hmem.1 μ.root μ.root_mem_parts; omega

/-- `shiftedMoebiusInvolution n` reverses `shiftedMoebiusSign` across `shiftedMoebiusSet n`. -/
theorem shiftedMoebiusSign_shiftedMoebiusInvolution {n : ℕ}
    {x : n.Partition ⊕ RootedPartition (n + 2)} (hx : x ∈ shiftedMoebiusSet n) :
    shiftedMoebiusSign (shiftedMoebiusInvolution n x) = -shiftedMoebiusSign x := by
  rcases x with p | μ
  · obtain ⟨_, heq, _, _, _, _, _, hprime⟩ := shiftedMoebiusInvolution_inl_spec p
    rw [heq, shiftedMoebiusSign_inr, shiftedMoebiusSign_inl,
      ArithmeticFunction.moebius_apply_prime hprime]
  · have hmem := inr_mem_shiftedMoebiusSet.mp hx
    by_cases hcp : smallestPrimeParam μ.root ≤ smallestPrimeParam μ.tailCount ∧
        μ.root.Prime
    · obtain ⟨_, heq, _⟩ := shiftedMoebiusInvolution_inr_of_prime_case1 hmem hcp
      rw [heq, shiftedMoebiusSign_inl, shiftedMoebiusSign_inr,
        ArithmeticFunction.moebius_apply_prime hcp.2]; omega
    · rw [shiftedMoebiusInvolution_inr_of_not_prime_case1 hmem hcp,
        shiftedMoebiusSign_inr, shiftedMoebiusSign_inr]
      have hk2 : 2 ≤ μ.root := hmem.1 μ.root μ.root_mem_parts
      simpa only [rootedMoebiusSign_def] using
        rootedMoebiusSign_moebiusInvolution_of_not_fixed hmem.2 (by omega)

end RootedPartition

/-- Cancellation form of the fourth Merca–Schmidt identity: for every $n \ge 0$,
$p(n) + \sum_{k=2}^{n+2} \mu(k)\,S_k^{\ge 2}(n + 2) = 0$. -/
theorem card_partition_add_sum_moebius_mul_restrictedPartCountSum_eq_zero (n : ℕ) :
    (Fintype.card n.Partition : ℤ) +
        ∑ k ∈ Finset.Icc 2 (n + 2),
          ArithmeticFunction.moebius k *
            (Nat.Partition.restrictedPartCountSum 2 k (n + 2) : ℤ) = 0 := by
  rw [← RootedPartition.sum_shiftedMoebiusSign_eq n]
  exact Finset.sum_eq_zero_of_fixedPointFree_signReversing
    (RootedPartition.shiftedMoebiusSet n)
    RootedPartition.shiftedMoebiusSign
    (RootedPartition.shiftedMoebiusInvolution n)
    (fun _ hx ↦ RootedPartition.shiftedMoebiusInvolution_mem hx)
    (fun x _ ↦ RootedPartition.shiftedMoebiusInvolution_involutive x)
    (fun _ hx ↦ RootedPartition.shiftedMoebiusInvolution_ne_self hx)
    (fun _ hx ↦ RootedPartition.shiftedMoebiusSign_shiftedMoebiusInvolution hx)

/-- **Fourth Merca–Schmidt Identity**: for every $n \ge 0$,
$p(n) = -\sum_{k=2}^{n+2} \mu(k)\,S_k^{\ge 2}(n + 2)$. -/
theorem card_partition_eq_neg_sum_moebius_mul_restrictedPartCountSum (n : ℕ) :
    (Fintype.card n.Partition : ℤ) =
      -∑ k ∈ Finset.Icc 2 (n + 2),
        ArithmeticFunction.moebius k *
          (Nat.Partition.restrictedPartCountSum 2 k (n + 2) : ℤ) := by
  have hzero := card_partition_add_sum_moebius_mul_restrictedPartCountSum_eq_zero n
  omega

end Papers.arxiv_2310_19098
