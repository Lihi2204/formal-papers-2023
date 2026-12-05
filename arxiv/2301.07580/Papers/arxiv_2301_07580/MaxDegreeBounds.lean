module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Giannelli, Giada Volpato, "Sylow
   branching coefficients and hook partitions", arXiv:2301.07580v1,
   https://arxiv.org/abs/2301.07580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07580.NonlinearThresholds

/-!
# Maximal-Degree Thresholds and Majority Bounds (Propositions 5.13, 5.14 & Observation 5.15)

This module completes the formalization of Section 5 of Eugenio Giannelli and Giada Volpato,
*Sylow branching coefficients and hook partitions* (`arXiv:2301.07580v1`) under standard Lean
axioms:

1. **Proposition 5.13 (`prop: bound_2power`, `main.tex:690–709`)**:
   - `hookDegreeSet_twoPow_alphaTwoPow`: $\mathcal{H}_{2^n}^{\alpha_{2^n}} =
     \bar{\mathcal{B}}_{2^n}(\tau_n)$ for all $n \in \mathbb{N}$.
   - `hookThresholdTwoPow_alphaTwoPow`: $t_n^{\alpha_{2^n}} = \tau_n$ for all $n \in \mathbb{N}$.
   - `three_le_natCard_alphaTwoPow_of_six_le`: for $n \ge 6$ and every
     $\lambda \in \mathcal{H}_{2^n}^{\alpha_{2^n}}$, $\chi^\lambda \downarrow_P$ has at least
     three distinct irreducible constituents of maximal degree $2^{\alpha_{2^n}}$.
2. **Proposition 5.14 (`prop: bound_n`, `main.tex:713–721`)**:
   - `hookDegreeSet_alphaNat_eq_hookBox_sum_tauBound` and `hookThreshold_alphaNat_eq_sum_tauBound`:
     for $n \ge 1$ with binary expansion $n = \sum_{i=1}^r 2^{e_i}$,
     $T_n^{\alpha_n} = \sum_{i=1}^r \tau_{e_i}$ and
     $\mathcal{H}_n^{\alpha_n} = \bar{\mathcal{B}}_n(\sum_{i=1}^r \tau_{e_i})$.
3. **Observation 5.15 (`main.tex:723–731`)**:
   - `hookBox_hookThreshold_alphaNat_subset`: $\bar{\mathcal{B}}_n(T_n^{\alpha_n}) =
     \mathcal{H}_n^{\alpha_n} \subseteq \mathcal{H}_n^k$ for all $k \in [0, \alpha_n]$.
   - `natCard_hookPartitions_le_two_mul_hookDegreeSet_alphaNat`: $|\mathcal{H}(n)| \le
     2 |\mathcal{H}_n^{\alpha_n}|$ for all $n \ge 1$.
   - `natCard_hookPartitions_lt_two_mul_hookDegreeSet_alphaNat`: strict majority
     $|\mathcal{H}(n)| < 2 |\mathcal{H}_n^{\alpha_n}|$ for all $n \ge 1$ with $n \ne 4$, together
     with the sharp boundary case `natCard_hookPartitions_eq_two_mul_hookDegreeSet_four` at $n = 4$.
4. **Non-vacuity witnesses**: concrete instantiations of the main theorems for $n = 12$ and
   $n = 64$.

## Source correspondence & errata

Source: `main.tex` (`arXiv:2301.07580v1`), Section 5,
lines 690–731. The base-case computations at $n = 4, 5, 6$, the convention $\tau_0 = 1$ for odd
$n$ in Proposition 5.14, and the exact $n = 4$ equality boundary of Observation 5.15 are documented
in `README.md#formalization-notes`.
-/

public section

open Finset
open TauCeti (spechtModuleℂ littlewoodRichardsonCoeff irreducibleCharacters irreducibleConstituents)
open Nat.Partition (hookPartition)
open scoped BigOperators

namespace Papers.arxiv_2301_07580

/-! ### Section 1: Maximal-Degree Wreath Decomposition Helpers -/

private noncomputable def twoPowConstit (m : ℕ) (lam : (2 ^ m).Partition) (k : ℕ) :
    Set (sylowTwoPowSubgroup m → ℂ) :=
  sylowConstituentsOfTwoPowDeg (sylowTwoPow m) lam k

private theorem twoPowConstit_finite (m : ℕ) (lam : (2 ^ m).Partition) (k : ℕ) :
    (twoPowConstit m lam k).Finite :=
  finite_sylowConstituentsOfTwoPowDeg (sylowTwoPow m) lam k

private theorem two_pow_succ_eq_add_max (n : ℕ) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  rw [pow_succ, mul_two]

private theorem eq_of_two_pow_cast_eq_max {a b : ℕ} (h : (2 ^ a : ℂ) = (2 ^ b : ℂ)) : a = b :=
  Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.cast_injective (R := ℂ) (by simpa using h))

private theorem equivCast_hookPartition_max {m n x : ℕ} (h : m = n) :
    Equiv.cast (congrArg Nat.Partition h) (hookPartition m x) = hookPartition n x := by
  subst h; rfl

private theorem rowLen_ofPartition_cast_max {a b : ℕ} (h : a = b) (lam : a.Partition) (i : ℕ) :
    (YoungDiagram.ofPartition (Equiv.cast (congrArg Nat.Partition h) lam)).rowLen i =
      (YoungDiagram.ofPartition lam).rowLen i := by
  subst h; rfl

private theorem mem_twoPowConstit_iff {n k : ℕ}
    [hP : Fintype (sylowTwoPowSubgroup n)] {lam : (2 ^ n).Partition}
    {φ : sylowTwoPowSubgroup n → ℂ} :
    φ ∈ twoPowConstit n lam k ↔
      φ ∈ irreducibleConstituents ℂ
        ((sylowTwoPowSubgroup n).resFDRep (spechtModuleℂ lam)).character ∧ φ 1 = (2 ^ k : ℂ) := by
  cases Subsingleton.elim (Fintype.ofFinite (sylowTwoPow n).toSubgroup) hP; rfl

private theorem groupChar_of_twoPowConstit {m k : ℕ} [Fintype (sylowTwoPowSubgroup m)]
    {μ : (2 ^ m).Partition} {φsub : sylowTwoPowSubgroup m → ℂ}
    (h : φsub ∈ twoPowConstit m μ k) :
    let φ := φsub ∘ sylowTwoPowMulEquiv m
    φ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m) ∧
      (φ ∘ (sylowTwoPowMulEquiv m).symm) ∈ irreducibleConstituents ℂ
        ((sylowTwoPowSubgroup m).resFDRep (spechtModuleℂ μ)).character ∧
      φ 1 = (2 ^ k : ℂ) := by
  obtain ⟨hc, hd⟩ := mem_twoPowConstit_iff.mp h
  refine ⟨comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv m)
    (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hc), ?_, by simpa using hd⟩
  rwa [show (φsub ∘ sylowTwoPowMulEquiv m) ∘ (sylowTwoPowMulEquiv m).symm = φsub from
    funext fun y ↦ congrArg φsub ((sylowTwoPowMulEquiv m).apply_symm_apply y)]

private theorem comp_sylowTwoPowMulEquiv_symm_inj_max {n : ℕ} {f g : sylowTwoPowGroup n → ℂ}
    (h : f ∘ (sylowTwoPowMulEquiv n).symm = g ∘ (sylowTwoPowMulEquiv n).symm) : f = g :=
  funext fun w ↦ by
    have hv := congrFun h (sylowTwoPowMulEquiv n w)
    simpa [Function.comp_apply] using hv

private theorem comp_sylowTwoPowMulEquiv_ne_max {n : ℕ} {a b : sylowTwoPowSubgroup n → ℂ}
    (h : a ≠ b) : (a ∘ sylowTwoPowMulEquiv n) ≠ (b ∘ sylowTwoPowMulEquiv n) := fun heq ↦
  h (funext fun z ↦ by
    have hv := congrFun heq ((sylowTwoPowMulEquiv n).symm z)
    simpa only [Function.comp_apply, MulEquiv.apply_symm_apply] using hv)

private theorem wreathIndChar_mem_twoPowConstit {m i j : ℕ}
    [Fintype (sylowTwoPowSubgroup m)]
    {lam : (2 ^ (m + 1)).Partition} {μ₁ μ₂ : (2 ^ m).Partition}
    (hlr : littlewoodRichardsonCoeff μ₁ μ₂
      (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add_max m)) lam) ≠ 0)
    {φ₁ φ₂ : sylowTwoPowGroup m → ℂ}
    (hφ₁ : φ₁ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m))
    (hφ₂ : φ₂ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m)) (hne : φ₁ ≠ φ₂)
    (hc₁ : (φ₁ ∘ (sylowTwoPowMulEquiv m).symm) ∈ irreducibleConstituents ℂ
      ((sylowTwoPowSubgroup m).resFDRep (spechtModuleℂ μ₁)).character)
    (hc₂ : (φ₂ ∘ (sylowTwoPowMulEquiv m).symm) ∈ irreducibleConstituents ℂ
      ((sylowTwoPowSubgroup m).resFDRep (spechtModuleℂ μ₂)).character)
    (hd₁ : φ₁ 1 = (2 ^ i : ℂ)) (hd₂ : φ₂ 1 = (2 ^ j : ℂ)) :
    (wreathIndChar (G := sylowTwoPowGroup m) φ₁ φ₂ ∘ (sylowTwoPowMulEquiv (m + 1)).symm) ∈
      twoPowConstit (m + 1) lam (i + j + 1) := by
  let _ : Fintype (sylowTwoPowSubgroup (m + 1)) := Fintype.ofFinite _
  rw [mem_twoPowConstit_iff]
  refine ⟨(wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_iff lam hφ₁ hφ₂ hne).mpr
    ⟨μ₁, μ₂, hlr, hc₁, hc₂⟩, ?_⟩
  change wreathIndChar (G := sylowTwoPowGroup m) φ₁ φ₂ ((sylowTwoPowMulEquiv (m + 1)).symm 1) =
    (2 ^ (i + j + 1) : ℂ)
  rw [map_one, wreathIndChar_twoPow_apply_one (n := m) rfl, hd₁, hd₂, pow_succ, pow_add]; ring

private theorem wreathIndChar_sub_eq_iff_max {m : ℕ} {a b c d : sylowTwoPowGroup m → ℂ}
    (ha : a ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m))
    (hb : b ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m))
    (hc : c ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m))
    (hd : d ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m)) :
    (wreathIndChar (G := sylowTwoPowGroup m) a b ∘ (sylowTwoPowMulEquiv (m + 1)).symm) =
      (wreathIndChar (G := sylowTwoPowGroup m) c d ∘ (sylowTwoPowMulEquiv (m + 1)).symm) ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  ⟨fun h ↦ (wreathIndChar_eq_iff ha hb hc hd).mp (comp_sylowTwoPowMulEquiv_symm_inj_max h),
   fun h ↦ congrArg (· ∘ (sylowTwoPowMulEquiv (m + 1)).symm)
     ((wreathIndChar_eq_iff ha hb hc hd).mpr h)⟩

private theorem three_le_natCard_of_three_max {α : Type*} {S : Set α} (hS : S.Finite)
    {x₁ x₂ x₃ : α} (h₁ : x₁ ∈ S) (h₂ : x₂ ∈ S) (h₃ : x₃ ∈ S)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) : 3 ≤ Nat.card S := by
  rw [Nat.card_coe_set_eq]
  have hsub : ({x₁, x₂, x₃} : Set α) ⊆ S :=
    Set.insert_subset h₁ (Set.insert_subset h₂ (Set.singleton_subset_iff.mpr h₃))
  calc 3 = ({x₁, x₂, x₃} : Set α).ncard := by
        rw [Set.ncard_insert_of_notMem (by simp [h12, h13]),
          Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]
    _ ≤ S.ncard := Set.ncard_le_ncard hsub hS

private theorem sdiff_singleton_nonempty_of_three_le {α : Type*} {S : Set α} (hS : S.Finite)
    (h3 : 3 ≤ Nat.card S) (x : α) : (S \ {x}).Nonempty := by
  refine Set.nonempty_of_ncard_ne_zero ?_
  rw [Nat.card_coe_set_eq] at h3
  by_cases hx : x ∈ S
  · have hins : insert x (S \ {x}) = S := by
      ext y; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun h ↦ h ▸ hx) And.left,
        fun hy ↦ by by_cases hyx : y = x <;> simp [hyx, hy]⟩
    have hc := Set.ncard_insert_of_notMem (a := x) (s := S \ {x}) (by simp) hS.sdiff
    rw [hins] at hc; omega
  · rw [Set.sdiff_singleton_eq_self hx]; omega

/-- For $m \ge 3$ and any hook partition $\lambda \in \mathcal{H}(2^{m+1})$, every maximal-degree
constituent $\varphi \in \mathrm{Irr}(\chi^\lambda \downarrow_{P_{2^{m+1}}} \mid
2^{\alpha_{2^{m+1}}})$ is induced from a pair of distinct maximal-degree characters
$\gamma \ne \delta \in \mathrm{Irr}(P_{2^m})$ arising from a Littlewood–Richardson pair
$(\mu_1, \mu_2)$ of hook partitions of $2^m$. -/
private theorem maxDeg_sylowTwoPow_decomp {m : ℕ} (hm : 3 ≤ m)
    {lam : (2 ^ (m + 1)).Partition} (hlam : lam ∈ hookPartitions (2 ^ (m + 1)))
    {φ : sylowTwoPowSubgroup (m + 1) → ℂ}
    (hφ : φ ∈ twoPowConstit (m + 1) lam (alphaTwoPow (m + 1))) :
    ∃ γ δ : sylowTwoPowGroup m → ℂ,
      γ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m) ∧
      δ ∈ irreducibleCharacters ℂ (sylowTwoPowGroup m) ∧
      γ ≠ δ ∧
      φ = wreathIndChar (G := sylowTwoPowGroup m) γ δ ∘ (sylowTwoPowMulEquiv (m + 1)).symm ∧
      ∃ μ₁ ∈ hookPartitions (2 ^ m), ∃ μ₂ ∈ hookPartitions (2 ^ m),
        littlewoodRichardsonCoeff μ₁ μ₂
            (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add_max m)) lam) ≠ 0 ∧
        (γ ∘ (sylowTwoPowMulEquiv m).symm) ∈ twoPowConstit m μ₁ (alphaTwoPow m) ∧
        (δ ∘ (sylowTwoPowMulEquiv m).symm) ∈ twoPowConstit m μ₂ (alphaTwoPow m) := by
  let _ : Fintype (sylowTwoPowSubgroup m) := Fintype.ofFinite _
  let _ : Fintype (sylowTwoPowSubgroup (m + 1)) := Fintype.ofFinite _
  have hα : alphaTwoPow (m + 1) = 2 * alphaTwoPow m + 1 := alphaTwoPow_succ_of_three_le hm
  obtain ⟨hconst, hdeg⟩ := mem_twoPowConstit_iff.mp hφ
  set θ : sylowTwoPowGroup (m + 1) → ℂ := φ ∘ sylowTwoPowMulEquiv (m + 1)
  have hθ_back : θ ∘ (sylowTwoPowMulEquiv (m + 1)).symm = φ :=
    funext fun x ↦ congrArg φ ((sylowTwoPowMulEquiv (m + 1)).apply_symm_apply x)
  have hθirr : (θ : TauCeti.PermutationWreathProduct (sylowTwoPowGroup m)
      (Multiplicative (ZMod 2)) (ZMod 2) → ℂ) ∈
      irreducibleCharacters ℂ (TauCeti.PermutationWreathProduct (sylowTwoPowGroup m)
        (Multiplicative (ZMod 2)) (ZMod 2)) :=
    comp_mem_irreducibleCharacters_of_mulEquiv (sylowTwoPowMulEquiv (m + 1))
      (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hconst)
  have hθdeg : θ 1 = (2 ^ alphaTwoPow (m + 1) : ℂ) := by simpa [θ] using hdeg
  rcases (mem_irreducibleCharacters_cyclicWreath_two_iff (G := sylowTwoPowGroup m)).mp hθirr with
    ⟨ψ, hψ, α, hαirr, heq⟩ | ⟨γ, hγ, δ, hδ, hne, heq⟩
  · exfalso
    obtain ⟨d, _, hd⟩ := eq_two_pow_of_mem_irr_sylowTwoPowGroup hψ
    rw [wreathExtendChar_twoPow_apply_one hαirr heq, hd] at hθdeg
    have h2d : alphaTwoPow (m + 1) = 2 * d :=
      eq_of_two_pow_cast_eq_max (by rw [← hθdeg, ← pow_mul, mul_comm])
    omega
  · obtain ⟨i, hiα, hi⟩ := eq_two_pow_of_mem_irr_sylowTwoPowGroup hγ
    obtain ⟨j, hjα, hj⟩ := eq_two_pow_of_mem_irr_sylowTwoPowGroup hδ
    have hij : i + j + 1 = alphaTwoPow (m + 1) := by
      rw [wreathIndChar_twoPow_apply_one heq, hi, hj] at hθdeg
      exact (eq_of_two_pow_cast_eq_max (by rw [pow_succ, pow_add, ← hθdeg]; ring)).symm
    have hi_eq : i = alphaTwoPow m := by omega
    have hj_eq : j = alphaTwoPow m := by omega
    have hφ_eq : φ = wreathIndChar (G := sylowTwoPowGroup m) γ δ ∘
        (sylowTwoPowMulEquiv (m + 1)).symm :=
      hθ_back.symm.trans (congrArg (· ∘ (sylowTwoPowMulEquiv (m + 1)).symm) heq)
    obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hlr, hc₁, hc₂⟩ :=
      (wreathIndChar_mem_irreducibleConstituents_sylowTwoPow_hook_iff hlam hγ hδ hne).mp
        (hφ_eq ▸ hconst)
    refine ⟨γ, δ, hγ, hδ, hne, hφ_eq, μ₁, hμ₁, μ₂, hμ₂, hlr, ?_, ?_⟩
    · exact mem_twoPowConstit_iff.mpr ⟨hc₁, by simpa [hi_eq] using hi⟩
    · exact mem_twoPowConstit_iff.mpr ⟨hc₂, by simpa [hj_eq] using hj⟩

/-! ### Section 2: Base Cases $n = 4, 5, 6$ for Proposition 5.13 -/

/-- Exact constituent basis at $n = 3$: four pairwise distinct degree-$4$ characters
$\theta_0, \theta_1, \theta_2, \theta_3$ of $P_8$ such that
$\mathrm{Irr}(\chi^{(7,1)}\downarrow \mid 4) = \{\theta_0\}$,
$\mathrm{Irr}(\chi^{(6,1^2)}\downarrow \mid 4) = \{\theta_0, \theta_1, \theta_2\}$, and
$\theta_3 \in \mathrm{Irr}(\chi^{(5,1^3)}\downarrow \mid 4)$. -/
private theorem exists_eight_degFour_basis :
    ∃ θ₀ θ₁ θ₂ θ₃ : sylowTwoPowSubgroup 3 → ℂ,
      θ₀ ≠ θ₁ ∧ θ₀ ≠ θ₂ ∧ θ₀ ≠ θ₃ ∧ θ₁ ≠ θ₂ ∧ θ₁ ≠ θ₃ ∧ θ₂ ≠ θ₃ ∧
      twoPowConstit 3 (hookPartition (2 ^ 3) 1) 2 = {θ₀} ∧
      twoPowConstit 3 (hookPartition (2 ^ 3) 2) 2 = {θ₀, θ₁, θ₂} ∧
      θ₃ ∈ twoPowConstit 3 (hookPartition (2 ^ 3) 3) 2 := by
  set θ₀ : sylowTwoPowSubgroup 3 → ℂ := hookOneConstituent 3 2
  have h1 : twoPowConstit 3 (hookPartition (2 ^ 3) 1) 2 = {θ₀} :=
    sylowConstituentsOfTwoPowDeg_eight_one_two_eq
  have hsub12 : twoPowConstit 3 (hookPartition (2 ^ 3) 1) 2 ⊆
      twoPowConstit 3 (hookPartition (2 ^ 3) 2) 2 :=
    sylowConstituentsOfTwoPowDeg_eight_one_subset_eight_two (sylowTwoPow 3)
  have hθ₀_in2 : θ₀ ∈ twoPowConstit 3 (hookPartition (2 ^ 3) 2) 2 :=
    hsub12 (by rw [h1]; exact Set.mem_singleton θ₀)
  have hfin2 : (twoPowConstit 3 (hookPartition (2 ^ 3) 2) 2).Finite :=
    twoPowConstit_finite 3 _ 2
  have hdiff2 : (twoPowConstit 3 (hookPartition (2 ^ 3) 2) 2 \ {θ₀}).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]; exact natCard_sylowConstituents_eight_two_sdiff_one
  obtain ⟨θ₁, θ₂, h12, hdiff_eq⟩ := Set.ncard_eq_two.mp hdiff2
  have hθ₁_mem : θ₁ ∈ twoPowConstit 3 (hookPartition (2 ^ 3) 2) 2 \ {θ₀} :=
    hdiff_eq ▸ Set.mem_insert θ₁ {θ₂}
  have hθ₂_mem : θ₂ ∈ twoPowConstit 3 (hookPartition (2 ^ 3) 2) 2 \ {θ₀} :=
    hdiff_eq ▸ Set.mem_insert_of_mem θ₁ (Set.mem_singleton θ₂)
  have h01 : θ₀ ≠ θ₁ := fun h ↦ hθ₁_mem.2 (h ▸ Set.mem_singleton θ₀)
  have h02 : θ₀ ≠ θ₂ := fun h ↦ hθ₂_mem.2 (h ▸ Set.mem_singleton θ₀)
  have h2_eq : twoPowConstit 3 (hookPartition (2 ^ 3) 2) 2 = {θ₀, θ₁, θ₂} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases hx0 : x = θ₀
      · exact Or.inl hx0
      · have hx' : x ∈ ({θ₁, θ₂} : Set (sylowTwoPowSubgroup 3 → ℂ)) := hdiff_eq ▸ ⟨hx, hx0⟩
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using Or.inr hx'
    · rintro (rfl | rfl | rfl)
      · exact hθ₀_in2
      · exact hθ₁_mem.1
      · exact hθ₂_mem.1
  have hcard3 : (twoPowConstit 3 (hookPartition (2 ^ 3) 3) 2).ncard = 5 := by
    rw [← Nat.card_coe_set_eq]; exact (natCard_sylowConstituents_eight_three (sylowTwoPow 3)).2.2
  have hcard2 : (twoPowConstit 3 (hookPartition (2 ^ 3) 2) 2).ncard = 3 := by
    rw [← Nat.card_coe_set_eq]; exact (natCard_sylowConstituents_eight_two (sylowTwoPow 3)).2.2
  have hnot_sub : ¬ (twoPowConstit 3 (hookPartition (2 ^ 3) 3) 2 ⊆
      twoPowConstit 3 (hookPartition (2 ^ 3) 2) 2) := fun hsub ↦ by
    have := Set.ncard_le_ncard hsub hfin2; omega
  obtain ⟨θ₃, hθ₃_in3, hθ₃_not2⟩ := Set.not_subset.mp hnot_sub
  rw [h2_eq] at hθ₃_not2
  have h03 : θ₀ ≠ θ₃ := fun h ↦ hθ₃_not2 (h ▸ Set.mem_insert θ₀ _)
  have h13 : θ₁ ≠ θ₃ := fun h ↦ hθ₃_not2 (h ▸ Set.mem_insert_of_mem θ₀ (Set.mem_insert θ₁ _))
  have h23 : θ₂ ≠ θ₃ := fun h ↦
    hθ₃_not2 (h ▸ Set.mem_insert_of_mem θ₀ (Set.mem_insert_of_mem θ₁ (Set.mem_singleton θ₂)))
  exact ⟨θ₀, θ₁, θ₂, θ₃, h01, h02, h03, h12, h13, h23, h1, h2_eq, hθ₃_in3⟩

/-- Base case $n = 4$ ($\alpha_{16} = 5$, $\tau_4 = 13$). -/
private theorem base_case_four :
    hookDegreeSet (sylowTwoPow 4) 5 = hookBox (2 ^ 4) 13 ∧
    ∃ η₁ η₂ η₃ η₄ : sylowTwoPowSubgroup 4 → ℂ,
      η₁ ≠ η₂ ∧ η₁ ≠ η₃ ∧ η₁ ≠ η₄ ∧ η₂ ≠ η₃ ∧ η₂ ≠ η₄ ∧ η₃ ≠ η₄ ∧
      twoPowConstit 4 (hookPartition (2 ^ 4) 3) 5 = {η₁, η₂} ∧
      η₃ ∈ twoPowConstit 4 (hookPartition (2 ^ 4) 4) 5 ∧
      η₄ ∈ twoPowConstit 4 (hookPartition (2 ^ 4) 4) 5 := by
  let _ : Fintype (sylowTwoPowSubgroup 3) := Fintype.ofFinite _
  let _ : Fintype (sylowTwoPowSubgroup 4) := Fintype.ofFinite _
  obtain ⟨θ₀, θ₁, θ₂, θ₃, h01, h02, h03, h12, h13, h23, hS1, hS2, hθ₃⟩ :=
    exists_eight_degFour_basis
  have hθ₀_1 : θ₀ ∈ twoPowConstit 3 (hookPartition (2 ^ 3) 1) 2 := by rw [hS1]; simp
  have hθ₁_2 : θ₁ ∈ twoPowConstit 3 (hookPartition (2 ^ 3) 2) 2 := by rw [hS2]; simp
  have hθ₂_2 : θ₂ ∈ twoPowConstit 3 (hookPartition (2 ^ 3) 2) 2 := by rw [hS2]; simp
  obtain ⟨hg₀, hc₀, hd₀⟩ := groupChar_of_twoPowConstit hθ₀_1
  obtain ⟨hg₁, hc₁, hd₁⟩ := groupChar_of_twoPowConstit hθ₁_2
  obtain ⟨hg₂, hc₂, hd₂⟩ := groupChar_of_twoPowConstit hθ₂_2
  obtain ⟨hg₃, hc₃, hd₃⟩ := groupChar_of_twoPowConstit hθ₃
  set g₀ := θ₀ ∘ sylowTwoPowMulEquiv 3
  set g₁ := θ₁ ∘ sylowTwoPowMulEquiv 3
  set g₂ := θ₂ ∘ sylowTwoPowMulEquiv 3
  set g₃ := θ₃ ∘ sylowTwoPowMulEquiv 3
  have hg01 : g₀ ≠ g₁ := comp_sylowTwoPowMulEquiv_ne_max h01
  have hg02 : g₀ ≠ g₂ := comp_sylowTwoPowMulEquiv_ne_max h02
  have hg03 : g₀ ≠ g₃ := comp_sylowTwoPowMulEquiv_ne_max h03
  have hg12 : g₁ ≠ g₂ := comp_sylowTwoPowMulEquiv_ne_max h12
  have hg13 : g₁ ≠ g₃ := comp_sylowTwoPowMulEquiv_ne_max h13
  have hg23 : g₂ ≠ g₃ := comp_sylowTwoPowMulEquiv_ne_max h23
  set η₁ : sylowTwoPowSubgroup 4 → ℂ :=
    wreathIndChar (G := sylowTwoPowGroup 3) g₀ g₁ ∘ (sylowTwoPowMulEquiv 4).symm
  set η₂ : sylowTwoPowSubgroup 4 → ℂ :=
    wreathIndChar (G := sylowTwoPowGroup 3) g₀ g₂ ∘ (sylowTwoPowMulEquiv 4).symm
  set η₃ : sylowTwoPowSubgroup 4 → ℂ :=
    wreathIndChar (G := sylowTwoPowGroup 3) g₁ g₂ ∘ (sylowTwoPowMulEquiv 4).symm
  set η₄ : sylowTwoPowSubgroup 4 → ℂ :=
    wreathIndChar (G := sylowTwoPowGroup 3) g₀ g₃ ∘ (sylowTwoPowMulEquiv 4).symm
  have hη12 : η₁ ≠ η₂ := fun h ↦ by
    rcases (wreathIndChar_sub_eq_iff_max hg₀ hg₁ hg₀ hg₂).mp h with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hg12 h'
    · exact hg02 h'
  have hη13 : η₁ ≠ η₃ := fun h ↦ by
    rcases (wreathIndChar_sub_eq_iff_max hg₀ hg₁ hg₁ hg₂).mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact hg01 h'
    · exact hg02 h'
  have hη14 : η₁ ≠ η₄ := fun h ↦ by
    rcases (wreathIndChar_sub_eq_iff_max hg₀ hg₁ hg₀ hg₃).mp h with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hg13 h'
    · exact hg03 h'
  have hη23 : η₂ ≠ η₃ := fun h ↦ by
    rcases (wreathIndChar_sub_eq_iff_max hg₀ hg₂ hg₁ hg₂).mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact hg01 h'
    · exact hg02 h'
  have hη24 : η₂ ≠ η₄ := fun h ↦ by
    rcases (wreathIndChar_sub_eq_iff_max hg₀ hg₂ hg₀ hg₃).mp h with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hg23 h'
    · exact hg03 h'
  have hη34 : η₃ ≠ η₄ := fun h ↦ by
    rcases (wreathIndChar_sub_eq_iff_max hg₁ hg₂ hg₀ hg₃).mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact hg01 h'.symm
    · exact hg13 h'
  have hlr_12_3 : littlewoodRichardsonCoeff (hookPartition (2 ^ 3) 1) (hookPartition (2 ^ 3) 2)
      (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add_max 3))
        (hookPartition (2 ^ 4) 3)) ≠ 0 := by
    rw [equivCast_hookPartition_max (two_pow_succ_eq_add_max 3),
      littlewoodRichardsonCoeff_hookPartition (by decide) (by decide) (by decide)]; decide
  have hlr_22_4 : littlewoodRichardsonCoeff (hookPartition (2 ^ 3) 2) (hookPartition (2 ^ 3) 2)
      (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add_max 3))
        (hookPartition (2 ^ 4) 4)) ≠ 0 := by
    rw [equivCast_hookPartition_max (two_pow_succ_eq_add_max 3),
      littlewoodRichardsonCoeff_hookPartition (by decide) (by decide) (by decide)]; decide
  have hlr_13_4 : littlewoodRichardsonCoeff (hookPartition (2 ^ 3) 1) (hookPartition (2 ^ 3) 3)
      (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add_max 3))
        (hookPartition (2 ^ 4) 4)) ≠ 0 := by
    rw [equivCast_hookPartition_max (two_pow_succ_eq_add_max 3),
      littlewoodRichardsonCoeff_hookPartition (by decide) (by decide) (by decide)]; decide
  have hη₁_mem : η₁ ∈ twoPowConstit 4 (hookPartition (2 ^ 4) 3) 5 :=
    wreathIndChar_mem_twoPowConstit (m := 3) (i := 2) (j := 2) hlr_12_3
      hg₀ hg₁ hg01 hc₀ hc₁ hd₀ hd₁
  have hη₂_mem : η₂ ∈ twoPowConstit 4 (hookPartition (2 ^ 4) 3) 5 :=
    wreathIndChar_mem_twoPowConstit (m := 3) (i := 2) (j := 2) hlr_12_3
      hg₀ hg₂ hg02 hc₀ hc₂ hd₀ hd₂
  have hη₃_mem : η₃ ∈ twoPowConstit 4 (hookPartition (2 ^ 4) 4) 5 :=
    wreathIndChar_mem_twoPowConstit (m := 3) (i := 2) (j := 2) hlr_22_4
      hg₁ hg₂ hg12 hc₁ hc₂ hd₁ hd₂
  have hη₄_mem : η₄ ∈ twoPowConstit 4 (hookPartition (2 ^ 4) 4) 5 :=
    wreathIndChar_mem_twoPowConstit (m := 3) (i := 2) (j := 2) hlr_13_4
      hg₀ hg₃ hg03 hc₀ hc₃ hd₀ hd₃
  have hH3 : hookDegreeSet (sylowTwoPow 3) 2 = hookBox (2 ^ 3) 7 :=
    hookDegreeSet_eight_two (sylowTwoPow 3)
  have hS4_3 : twoPowConstit 4 (hookPartition (2 ^ 4) 3) 5 = {η₁, η₂} := by
    ext φ; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hφ
      obtain ⟨γ, δ, hγ, hδ, hne, rfl, μ₁, hμ₁, μ₂, hμ₂, hlr, hγm, hδm⟩ :=
        maxDeg_sylowTwoPow_decomp (m := 3) le_rfl (hookPartition_mem_hookPartitions (by decide)) hφ
      have hμ₁_box : μ₁ ∈ hookBox (2 ^ 3) 7 := by
        rw [← hH3]
        exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow 3)).mpr ⟨hμ₁, ⟨_, hγm⟩⟩
      have hμ₂_box : μ₂ ∈ hookBox (2 ^ 3) 7 := by
        rw [← hH3]
        exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow 3)).mpr ⟨hμ₂, ⟨_, hδm⟩⟩
      have hrow_le := rowLen_zero_le_add_of_littlewoodRichardsonCoeff_ne_zero hlr
      rw [rowLen_ofPartition_cast_max (two_pow_succ_eq_add_max 3) _ 0,
        Nat.Partition.rowLen_ofPartition_hookPartition_zero (by decide)] at hrow_le
      have hr₁ := (mem_hookBox_iff.mp hμ₁_box).1.1
      have hr₂ := (mem_hookBox_iff.mp hμ₂_box).1.1
      have hnot77 : ¬ ((YoungDiagram.ofPartition μ₁).rowLen 0 = 7 ∧
          (YoungDiagram.ofPartition μ₂).rowLen 0 = 7) := by
        rintro ⟨he1, he2⟩
        have hm1 : μ₁ = hookPartition (2 ^ 3) 1 := by
          obtain ⟨u, hu, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₁
          rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at he1; congr 1; omega
        have hm2 : μ₂ = hookPartition (2 ^ 3) 1 := by
          obtain ⟨u, hu, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₂
          rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at he2; congr 1; omega
        rw [hm1, alphaTwoPow_three, hS1, Set.mem_singleton_iff] at hγm
        rw [hm2, alphaTwoPow_three, hS1, Set.mem_singleton_iff] at hδm
        exact hne (comp_sylowTwoPowMulEquiv_symm_inj_max (hγm.trans hδm.symm))
      have hcases : ((YoungDiagram.ofPartition μ₁).rowLen 0 = 7 ∧
            (YoungDiagram.ofPartition μ₂).rowLen 0 = 6) ∨
          ((YoungDiagram.ofPartition μ₁).rowLen 0 = 6 ∧
            (YoungDiagram.ofPartition μ₂).rowLen 0 = 7) := by omega
      have hsolve : ∀ {a b : sylowTwoPowGroup 3 → ℂ},
          a ∈ irreducibleCharacters ℂ (sylowTwoPowGroup 3) →
          b ∈ irreducibleCharacters ℂ (sylowTwoPowGroup 3) → a ≠ b →
          (a ∘ (sylowTwoPowMulEquiv 3).symm) ∈ twoPowConstit 3 (hookPartition (2 ^ 3) 1) 2 →
          (b ∘ (sylowTwoPowMulEquiv 3).symm) ∈ twoPowConstit 3 (hookPartition (2 ^ 3) 2) 2 →
          (wreathIndChar (G := sylowTwoPowGroup 3) a b ∘ (sylowTwoPowMulEquiv 4).symm = η₁ ∨
            wreathIndChar (G := sylowTwoPowGroup 3) a b ∘ (sylowTwoPowMulEquiv 4).symm = η₂) := by
        intro a b _ _ hab ha1 hb2
        rw [hS1, Set.mem_singleton_iff] at ha1
        have ha_eq : a = g₀ := funext fun w ↦ by
          have hv := congrFun ha1 (sylowTwoPowMulEquiv 3 w); simpa [g₀] using hv
        rw [hS2] at hb2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb2
        rcases hb2 with hb0 | hb1 | hb2'
        · exact absurd (comp_sylowTwoPowMulEquiv_symm_inj_max (ha1.trans hb0.symm)) hab
        · left; subst ha_eq
          have hb_eq : b = g₁ := funext fun w ↦ by
            have hv := congrFun hb1 (sylowTwoPowMulEquiv 3 w); simpa [g₁] using hv
          subst hb_eq; rfl
        · right; subst ha_eq
          have hb_eq : b = g₂ := funext fun w ↦ by
            have hv := congrFun hb2' (sylowTwoPowMulEquiv 3 w); simpa [g₂] using hv
          subst hb_eq; rfl
      rcases hcases with ⟨he1, he2⟩ | ⟨he1, he2⟩
      · have hm1 : μ₁ = hookPartition (2 ^ 3) 1 := by
          obtain ⟨u, hu, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₁
          rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at he1; congr 1; omega
        have hm2 : μ₂ = hookPartition (2 ^ 3) 2 := by
          obtain ⟨u, hu, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₂
          rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at he2; congr 1; omega
        rw [hm1, alphaTwoPow_three] at hγm; rw [hm2, alphaTwoPow_three] at hδm
        exact hsolve hγ hδ hne hγm hδm
      · have hm1 : μ₁ = hookPartition (2 ^ 3) 2 := by
          obtain ⟨u, hu, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₁
          rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at he1; congr 1; omega
        have hm2 : μ₂ = hookPartition (2 ^ 3) 1 := by
          obtain ⟨u, hu, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₂
          rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at he2; congr 1; omega
        rw [hm1, alphaTwoPow_three] at hγm; rw [hm2, alphaTwoPow_three] at hδm
        have hswap : wreathIndChar (G := sylowTwoPowGroup 3) γ δ ∘ (sylowTwoPowMulEquiv 4).symm =
            wreathIndChar (G := sylowTwoPowGroup 3) δ γ ∘ (sylowTwoPowMulEquiv 4).symm :=
          (wreathIndChar_sub_eq_iff_max hγ hδ hδ hγ).mpr (Or.inr ⟨rfl, rfl⟩)
        rw [hswap]; exact hsolve hδ hγ hne.symm hδm hγm
    · rintro (rfl | rfl)
      · exact hη₁_mem
      · exact hη₂_mem
  have hH4 : hookDegreeSet (sylowTwoPow 4) 5 = hookBox (2 ^ 4) 13 := by
    refine Set.Subset.antisymm ?_ ?_
    · intro lam hlam
      have hcontra : ∀ lam' : (2 ^ 4).Partition,
          lam' ∈ hookDegreeSet (sylowTwoPow 4) 5 →
          14 ≤ (YoungDiagram.ofPartition lam').rowLen 0 → False := by
        intro lam' hlam' hrow
        obtain ⟨φ, hφ⟩ := ((mem_hookDegreeSet_iff_nonempty (sylowTwoPow 4)).mp hlam').2
        obtain ⟨γ, δ, _, _, hne, _, μ₁, hμ₁, μ₂, hμ₂, hlr, hγm, hδm⟩ :=
          maxDeg_sylowTwoPow_decomp (m := 3) le_rfl hlam'.1 hφ
        have hμ₁_box : μ₁ ∈ hookBox (2 ^ 3) 7 := by
          rw [← hH3]
          exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow 3)).mpr ⟨hμ₁, ⟨_, hγm⟩⟩
        have hμ₂_box : μ₂ ∈ hookBox (2 ^ 3) 7 := by
          rw [← hH3]
          exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow 3)).mpr ⟨hμ₂, ⟨_, hδm⟩⟩
        have hrow_le := rowLen_zero_le_add_of_littlewoodRichardsonCoeff_ne_zero hlr
        rw [rowLen_ofPartition_cast_max (two_pow_succ_eq_add_max 3) _ 0] at hrow_le
        have hr₁ := (mem_hookBox_iff.mp hμ₁_box).1.1
        have hr₂ := (mem_hookBox_iff.mp hμ₂_box).1.1
        have hm1 : μ₁ = hookPartition (2 ^ 3) 1 := by
          obtain ⟨u, hu, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₁
          rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at hr₁ hrow_le; congr 1; omega
        have hm2 : μ₂ = hookPartition (2 ^ 3) 1 := by
          obtain ⟨u, hu, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₂
          rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at hr₂ hrow_le; congr 1; omega
        rw [hm1, alphaTwoPow_three, hS1, Set.mem_singleton_iff] at hγm
        rw [hm2, alphaTwoPow_three, hS1, Set.mem_singleton_iff] at hδm
        exact hne (comp_sylowTwoPowMulEquiv_symm_inj_max (hγm.trans hδm.symm))
      by_contra hnot
      have hbox_not : ¬ ((YoungDiagram.ofPartition lam).rowLen 0 ≤ 13 ∧
          (YoungDiagram.ofPartition lam).colLen 0 ≤ 13) := fun hc ↦
        hnot (mem_hookBox_iff.mpr ⟨hc, hlam.1⟩)
      rcases not_and_or.mp hbox_not with hrow | hcol
      · exact hcontra lam hlam (by omega)
      · refine hcontra lam.conjugate ((conj_mem_hookDegreeSet_iff _ _).mpr hlam) ?_
        rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]; omega
    · intro lam hlam
      have hmemD : Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add_max 3)) lam ∈
          hookDiamond (hookBox (2 ^ 3) 7) (hookBox (2 ^ 3) 6) := by
        rw [hookBox_hookDiamond_eq_nat (by decide) (by decide) (by decide) (by decide),
          cast_mem_hookBox_iff (two_pow_succ_eq_add_max 3)]
        exact hlam
      obtain ⟨⟨μ₁, hμ₁, μ₂, hμ₂, hlr⟩, _⟩ := mem_hookDiamond_iff.mp hmemD
      have hμ₁_mem : μ₁ ∈ hookDegreeSet (sylowTwoPow 3) 2 :=
        (hookDegreeSet_eight_two (sylowTwoPow 3)).symm ▸ hμ₁
      obtain ⟨p₁, hp₁⟩ := ((mem_hookDegreeSet_iff_nonempty (sylowTwoPow 3)).mp hμ₁_mem).2
      have ht32 : hookThresholdTwoPow 3 2 = 7 :=
        hookThresholdTwoPow_eq_of_eq (by decide) (sylowTwoPow 3) (by decide) (by decide)
          (hookDegreeSet_eight_two _)
      have hμ₂_3 : 3 ≤ Nat.card (twoPowConstit 3 μ₂ 2) :=
        (hookThresholdTwoPow_spec (n := 3) (k := 2) (by decide)).2.2.2.2 (by decide) μ₂
          (by rwa [ht32])
      obtain ⟨p₂, hp₂, hp2ne⟩ :=
        sdiff_singleton_nonempty_of_three_le (twoPowConstit_finite 3 μ₂ 2) hμ₂_3 p₁
      obtain ⟨hφ₁, hc₁', hd₁'⟩ := groupChar_of_twoPowConstit hp₁
      obtain ⟨hφ₂, hc₂', hd₂'⟩ := groupChar_of_twoPowConstit hp₂
      have hp12 : p₁ ≠ p₂ := fun h ↦ hp2ne (h ▸ Set.mem_singleton p₁)
      have hmem4 := wreathIndChar_mem_twoPowConstit (m := 3) (i := 2) (j := 2) hlr.ne'
        hφ₁ hφ₂ (comp_sylowTwoPowMulEquiv_ne_max hp12) hc₁' hc₂' hd₁' hd₂'
      exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow 4)).mpr
        ⟨(mem_hookBox_iff.mp hlam).2, ⟨_, hmem4⟩⟩
  exact ⟨hH4, η₁, η₂, η₃, η₄, hη12, hη13, hη14, hη23, hη24, hη34, hS4_3, hη₃_mem, hη₄_mem⟩

/-- Base case $n = 5$ ($\alpha_{32} = 11$, $\tau_5 = 26$). -/
private theorem base_case_five :
    hookDegreeSet (sylowTwoPow 5) 11 = hookBox (2 ^ 5) 26 ∧
    ∃ σ τ₁ τ₂ τ₃ : sylowTwoPowSubgroup 5 → ℂ,
      σ ≠ τ₁ ∧ σ ≠ τ₂ ∧ σ ≠ τ₃ ∧ τ₁ ≠ τ₂ ∧ τ₁ ≠ τ₃ ∧ τ₂ ≠ τ₃ ∧
      twoPowConstit 5 (hookPartition (2 ^ 5) 6) 11 = {σ} ∧
      τ₁ ∈ twoPowConstit 5 (hookPartition (2 ^ 5) 7) 11 ∧
      τ₂ ∈ twoPowConstit 5 (hookPartition (2 ^ 5) 7) 11 ∧
      τ₃ ∈ twoPowConstit 5 (hookPartition (2 ^ 5) 7) 11 := by
  let _ : Fintype (sylowTwoPowSubgroup 4) := Fintype.ofFinite _
  let _ : Fintype (sylowTwoPowSubgroup 5) := Fintype.ofFinite _
  obtain ⟨hH4, η₁, η₂, η₃, η₄, h12, h13, h14, h23, h24, h34, hS4_3, hη₃, hη₄⟩ := base_case_four
  have hη₁ : η₁ ∈ twoPowConstit 4 (hookPartition (2 ^ 4) 3) 5 := by rw [hS4_3]; simp
  have hη₂ : η₂ ∈ twoPowConstit 4 (hookPartition (2 ^ 4) 3) 5 := by rw [hS4_3]; simp
  obtain ⟨hg₁, hc₁, hd₁⟩ := groupChar_of_twoPowConstit hη₁
  obtain ⟨hg₂, hc₂, hd₂⟩ := groupChar_of_twoPowConstit hη₂
  obtain ⟨hg₃, hc₃, hd₃⟩ := groupChar_of_twoPowConstit hη₃
  obtain ⟨hg₄, hc₄, hd₄⟩ := groupChar_of_twoPowConstit hη₄
  set g₁ := η₁ ∘ sylowTwoPowMulEquiv 4
  set g₂ := η₂ ∘ sylowTwoPowMulEquiv 4
  set g₃ := η₃ ∘ sylowTwoPowMulEquiv 4
  set g₄ := η₄ ∘ sylowTwoPowMulEquiv 4
  have hg12 : g₁ ≠ g₂ := comp_sylowTwoPowMulEquiv_ne_max h12
  have hg13 : g₁ ≠ g₃ := comp_sylowTwoPowMulEquiv_ne_max h13
  have hg14 : g₁ ≠ g₄ := comp_sylowTwoPowMulEquiv_ne_max h14
  have hg23 : g₂ ≠ g₃ := comp_sylowTwoPowMulEquiv_ne_max h23
  have hg24 : g₂ ≠ g₄ := comp_sylowTwoPowMulEquiv_ne_max h24
  have hg34 : g₃ ≠ g₄ := comp_sylowTwoPowMulEquiv_ne_max h34
  set σ : sylowTwoPowSubgroup 5 → ℂ :=
    wreathIndChar (G := sylowTwoPowGroup 4) g₁ g₂ ∘ (sylowTwoPowMulEquiv 5).symm
  set τ₁ : sylowTwoPowSubgroup 5 → ℂ :=
    wreathIndChar (G := sylowTwoPowGroup 4) g₁ g₃ ∘ (sylowTwoPowMulEquiv 5).symm
  set τ₂ : sylowTwoPowSubgroup 5 → ℂ :=
    wreathIndChar (G := sylowTwoPowGroup 4) g₁ g₄ ∘ (sylowTwoPowMulEquiv 5).symm
  set τ₃ : sylowTwoPowSubgroup 5 → ℂ :=
    wreathIndChar (G := sylowTwoPowGroup 4) g₂ g₃ ∘ (sylowTwoPowMulEquiv 5).symm
  have hστ₁ : σ ≠ τ₁ := fun h ↦ by
    rcases (wreathIndChar_sub_eq_iff_max hg₁ hg₂ hg₁ hg₃).mp h with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hg23 h'
    · exact hg13 h'
  have hστ₂ : σ ≠ τ₂ := fun h ↦ by
    rcases (wreathIndChar_sub_eq_iff_max hg₁ hg₂ hg₁ hg₄).mp h with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hg24 h'
    · exact hg14 h'
  have hστ₃ : σ ≠ τ₃ := fun h ↦ by
    rcases (wreathIndChar_sub_eq_iff_max hg₁ hg₂ hg₂ hg₃).mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact hg12 h'
    · exact hg13 h'
  have hτ12 : τ₁ ≠ τ₂ := fun h ↦ by
    rcases (wreathIndChar_sub_eq_iff_max hg₁ hg₃ hg₁ hg₄).mp h with ⟨_, h'⟩ | ⟨h', _⟩
    · exact hg34 h'
    · exact hg14 h'
  have hτ13 : τ₁ ≠ τ₃ := fun h ↦ by
    rcases (wreathIndChar_sub_eq_iff_max hg₁ hg₃ hg₂ hg₃).mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact hg12 h'
    · exact hg13 h'
  have hτ23 : τ₂ ≠ τ₃ := fun h ↦ by
    rcases (wreathIndChar_sub_eq_iff_max hg₁ hg₄ hg₂ hg₃).mp h with ⟨h', _⟩ | ⟨h', _⟩
    · exact hg12 h'
    · exact hg13 h'
  have hlr_33_6 : littlewoodRichardsonCoeff (hookPartition (2 ^ 4) 3) (hookPartition (2 ^ 4) 3)
      (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add_max 4))
        (hookPartition (2 ^ 5) 6)) ≠ 0 := by
    rw [equivCast_hookPartition_max (two_pow_succ_eq_add_max 4),
      littlewoodRichardsonCoeff_hookPartition (by decide) (by decide) (by decide)]; decide
  have hlr_34_7 : littlewoodRichardsonCoeff (hookPartition (2 ^ 4) 3) (hookPartition (2 ^ 4) 4)
      (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add_max 4))
        (hookPartition (2 ^ 5) 7)) ≠ 0 := by
    rw [equivCast_hookPartition_max (two_pow_succ_eq_add_max 4),
      littlewoodRichardsonCoeff_hookPartition (by decide) (by decide) (by decide)]; decide
  have hσ_mem : σ ∈ twoPowConstit 5 (hookPartition (2 ^ 5) 6) 11 :=
    wreathIndChar_mem_twoPowConstit (m := 4) (i := 5) (j := 5) hlr_33_6
      hg₁ hg₂ hg12 hc₁ hc₂ hd₁ hd₂
  have hτ₁_mem : τ₁ ∈ twoPowConstit 5 (hookPartition (2 ^ 5) 7) 11 :=
    wreathIndChar_mem_twoPowConstit (m := 4) (i := 5) (j := 5) hlr_34_7
      hg₁ hg₃ hg13 hc₁ hc₃ hd₁ hd₃
  have hτ₂_mem : τ₂ ∈ twoPowConstit 5 (hookPartition (2 ^ 5) 7) 11 :=
    wreathIndChar_mem_twoPowConstit (m := 4) (i := 5) (j := 5) hlr_34_7
      hg₁ hg₄ hg14 hc₁ hc₄ hd₁ hd₄
  have hτ₃_mem : τ₃ ∈ twoPowConstit 5 (hookPartition (2 ^ 5) 7) 11 :=
    wreathIndChar_mem_twoPowConstit (m := 4) (i := 5) (j := 5) hlr_34_7
      hg₂ hg₃ hg23 hc₂ hc₃ hd₂ hd₃
  have hS5_6 : twoPowConstit 5 (hookPartition (2 ^ 5) 6) 11 = {σ} := by
    ext φ; simp only [Set.mem_singleton_iff]
    constructor
    · intro hφ
      obtain ⟨γ, δ, _, _, hne, rfl, μ₁, hμ₁, μ₂, hμ₂, hlr, hγm, hδm⟩ :=
        maxDeg_sylowTwoPow_decomp (m := 4) (by decide)
          (hookPartition_mem_hookPartitions (by decide)) hφ
      have hμ₁_box : μ₁ ∈ hookBox (2 ^ 4) 13 := by
        rw [← hH4]; exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow 4)).mpr ⟨hμ₁, ⟨_, hγm⟩⟩
      have hμ₂_box : μ₂ ∈ hookBox (2 ^ 4) 13 := by
        rw [← hH4]; exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow 4)).mpr ⟨hμ₂, ⟨_, hδm⟩⟩
      have hrow_le := rowLen_zero_le_add_of_littlewoodRichardsonCoeff_ne_zero hlr
      rw [rowLen_ofPartition_cast_max (two_pow_succ_eq_add_max 4) _ 0,
        Nat.Partition.rowLen_ofPartition_hookPartition_zero (by decide)] at hrow_le
      have hr₁ := (mem_hookBox_iff.mp hμ₁_box).1.1
      have hr₂ := (mem_hookBox_iff.mp hμ₂_box).1.1
      have hm1 : μ₁ = hookPartition (2 ^ 4) 3 := by
        obtain ⟨u, hu, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₁
        rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at hr₁ hrow_le; congr 1; omega
      have hm2 : μ₂ = hookPartition (2 ^ 4) 3 := by
        obtain ⟨u, hu, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₂
        rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at hr₂ hrow_le; congr 1; omega
      rw [hm1, alphaTwoPow_four, hS4_3] at hγm
      rw [hm2, alphaTwoPow_four, hS4_3] at hδm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hγm hδm
      rcases hγm with hγ1 | hγ2 <;> rcases hδm with hδ1 | hδ2
      · exact absurd (comp_sylowTwoPowMulEquiv_symm_inj_max (hγ1.trans hδ1.symm)) hne
      · have he1 : γ = g₁ := funext fun w ↦ by
          have := congrFun hγ1 (sylowTwoPowMulEquiv 4 w); simpa [g₁] using this
        have he2 : δ = g₂ := funext fun w ↦ by
          have := congrFun hδ2 (sylowTwoPowMulEquiv 4 w); simpa [g₂] using this
        subst he1; subst he2; rfl
      · have he1 : γ = g₂ := funext fun w ↦ by
          have := congrFun hγ2 (sylowTwoPowMulEquiv 4 w); simpa [g₂] using this
        have he2 : δ = g₁ := funext fun w ↦ by
          have := congrFun hδ1 (sylowTwoPowMulEquiv 4 w); simpa [g₁] using this
        subst he1; subst he2
        exact (wreathIndChar_sub_eq_iff_max hg₂ hg₁ hg₁ hg₂).mpr (Or.inr ⟨rfl, rfl⟩)
      · exact absurd (comp_sylowTwoPowMulEquiv_symm_inj_max (hγ2.trans hδ2.symm)) hne
    · rintro rfl; exact hσ_mem
  have hH5 : hookDegreeSet (sylowTwoPow 5) 11 = hookBox (2 ^ 5) 26 := by
    refine Set.Subset.antisymm ?_ ?_
    · intro lam hlam
      obtain ⟨φ, hφ⟩ := ((mem_hookDegreeSet_iff_nonempty (sylowTwoPow 5)).mp hlam).2
      obtain ⟨_, _, _, _, _, _, μ₁, hμ₁, μ₂, hμ₂, hlr, hγm, hδm⟩ :=
        maxDeg_sylowTwoPow_decomp (m := 4) (by decide) hlam.1 hφ
      have hμ₁_box : μ₁ ∈ hookBox (2 ^ 4) 13 := by
        rw [← hH4]; exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow 4)).mpr ⟨hμ₁, ⟨_, hγm⟩⟩
      have hμ₂_box : μ₂ ∈ hookBox (2 ^ 4) 13 := by
        rw [← hH4]; exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow 4)).mpr ⟨hμ₂, ⟨_, hδm⟩⟩
      have hmemD : Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add_max 4)) lam ∈
          hookDiamond (hookBox (2 ^ 4) 13) (hookBox (2 ^ 4) 13) :=
        mem_hookDiamond_iff.mpr ⟨⟨μ₁, hμ₁_box, μ₂, hμ₂_box, Nat.pos_of_ne_zero hlr⟩,
          (cast_mem_hookPartitions_iff (two_pow_succ_eq_add_max 4)).mpr hlam.1⟩
      rw [hookBox_hookDiamond_eq_nat (by decide) (by decide) (by decide) (by decide),
        cast_mem_hookBox_iff (two_pow_succ_eq_add_max 4)] at hmemD
      exact hmemD
    · intro lam hlam
      by_cases h25 : lam ∈ hookBox (2 ^ 5) 25
      · have hmemD : Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add_max 4)) lam ∈
            hookDiamond (hookBox (2 ^ 4) 13) (hookBox (2 ^ 4) 12) := by
          rw [hookBox_hookDiamond_eq_nat (by decide) (by decide) (by decide) (by decide),
            cast_mem_hookBox_iff (two_pow_succ_eq_add_max 4)]
          exact h25
        obtain ⟨⟨μ₁, hμ₁, μ₂, hμ₂, hlr⟩, _⟩ := mem_hookDiamond_iff.mp hmemD
        have hμ₁_mem : μ₁ ∈ hookDegreeSet (sylowTwoPow 4) 5 := hH4.symm ▸ hμ₁
        obtain ⟨p₁, hp₁⟩ := ((mem_hookDegreeSet_iff_nonempty (sylowTwoPow 4)).mp hμ₁_mem).2
        have ht45 : hookThresholdTwoPow 4 5 = 13 :=
          hookThresholdTwoPow_eq_of_eq (by decide) (sylowTwoPow 4) (by decide) (by decide) hH4
        have hμ₂_3 : 3 ≤ Nat.card (twoPowConstit 4 μ₂ 5) :=
          (hookThresholdTwoPow_spec (n := 4) (k := 5) (by decide)).2.2.2.2 (by decide) μ₂
            (by rwa [ht45])
        obtain ⟨p₂, hp₂, hp2ne⟩ :=
          sdiff_singleton_nonempty_of_three_le (twoPowConstit_finite 4 μ₂ 5) hμ₂_3 p₁
        obtain ⟨hφ₁, hc₁', hd₁'⟩ := groupChar_of_twoPowConstit hp₁
        obtain ⟨hφ₂, hc₂', hd₂'⟩ := groupChar_of_twoPowConstit hp₂
        have hp12 : p₁ ≠ p₂ := fun h ↦ hp2ne (h ▸ Set.mem_singleton p₁)
        have hmem5 := wreathIndChar_mem_twoPowConstit (m := 4) (i := 5) (j := 5) hlr.ne'
          hφ₁ hφ₂ (comp_sylowTwoPowMulEquiv_ne_max hp12) hc₁' hc₂' hd₁' hd₂'
        exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow 5)).mpr
          ⟨(mem_hookBox_iff.mp hlam).2, ⟨_, hmem5⟩⟩
      · obtain ⟨x, hx, rfl⟩ :=
          (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp (mem_hookBox_iff.mp hlam).2
        have hxb := (hookPartition_mem_hookBox_iff hx).mp hlam
        have hxnb : ¬ (2 ^ 5 - 25 ≤ x ∧ x + 1 ≤ 25) := fun hc ↦
          h25 ((hookPartition_mem_hookBox_iff hx).mpr hc)
        have h6mem : hookPartition (2 ^ 5) 6 ∈ hookDegreeSet (sylowTwoPow 5) 11 :=
          (mem_hookDegreeSet_iff_nonempty (sylowTwoPow 5)).mpr
            ⟨hookPartition_mem_hookPartitions (by decide), ⟨σ, hσ_mem⟩⟩
        rcases (by omega : x = 6 ∨ x = 25) with rfl | rfl
        · exact h6mem
        · rw [show hookPartition (2 ^ 5) 25 = (hookPartition (2 ^ 5) 6).conjugate by
            rw [hookPartition_conjugate (by decide)]; congr 1]
          exact (conj_mem_hookDegreeSet_iff _ _).mpr h6mem
  exact ⟨hH5, σ, τ₁, τ₂, τ₃, hστ₁, hστ₂, hστ₃, hτ12, hτ13, hτ23, hS5_6, hτ₁_mem, hτ₂_mem, hτ₃_mem⟩

/-- Base case $n = 6$ ($\alpha_{64} = 23$, $\tau_6 = 51$). -/
private theorem base_case_six :
    hookDegreeSet (sylowTwoPow 6) 23 = hookBox (2 ^ 6) 51 ∧
    ∀ lam ∈ hookBox (2 ^ 6) 51,
      3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow 6) lam 23) := by
  let _ : Fintype (sylowTwoPowSubgroup 5) := Fintype.ofFinite _
  let _ : Fintype (sylowTwoPowSubgroup 6) := Fintype.ofFinite _
  obtain ⟨hH5, σ, τ₁, τ₂, τ₃, hστ₁, hστ₂, hστ₃, hτ12, hτ13, hτ23, hS5_6, hτ₁, hτ₂, hτ₃⟩ :=
    base_case_five
  have hσ_mem : σ ∈ twoPowConstit 5 (hookPartition (2 ^ 5) 6) 11 := by rw [hS5_6]; simp
  obtain ⟨hgs, hcs, hds⟩ := groupChar_of_twoPowConstit hσ_mem
  obtain ⟨hg₁, hc₁, hd₁⟩ := groupChar_of_twoPowConstit hτ₁
  obtain ⟨hg₂, hc₂, hd₂⟩ := groupChar_of_twoPowConstit hτ₂
  obtain ⟨hg₃, hc₃, hd₃⟩ := groupChar_of_twoPowConstit hτ₃
  set gs := σ ∘ sylowTwoPowMulEquiv 5
  set g₁ := τ₁ ∘ sylowTwoPowMulEquiv 5
  set g₂ := τ₂ ∘ sylowTwoPowMulEquiv 5
  set g₃ := τ₃ ∘ sylowTwoPowMulEquiv 5
  have hgs1 : gs ≠ g₁ := comp_sylowTwoPowMulEquiv_ne_max hστ₁
  have hgs2 : gs ≠ g₂ := comp_sylowTwoPowMulEquiv_ne_max hστ₂
  have hgs3 : gs ≠ g₃ := comp_sylowTwoPowMulEquiv_ne_max hστ₃
  have hg12 : g₁ ≠ g₂ := comp_sylowTwoPowMulEquiv_ne_max hτ12
  have hg13 : g₁ ≠ g₃ := comp_sylowTwoPowMulEquiv_ne_max hτ13
  have hg23 : g₂ ≠ g₃ := comp_sylowTwoPowMulEquiv_ne_max hτ23
  have h51_3 : 3 ≤ Nat.card (twoPowConstit 6 (hookPartition (2 ^ 6) 13) 23) := by
    have hlr : littlewoodRichardsonCoeff (hookPartition (2 ^ 5) 6) (hookPartition (2 ^ 5) 7)
        (Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add_max 5))
          (hookPartition (2 ^ 6) 13)) ≠ 0 := by
      rw [equivCast_hookPartition_max (two_pow_succ_eq_add_max 5),
        littlewoodRichardsonCoeff_hookPartition (by decide) (by decide) (by decide)]; decide
    have hm1 := wreathIndChar_mem_twoPowConstit (m := 5) (i := 11) (j := 11) hlr
      hgs hg₁ hgs1 hcs hc₁ hds hd₁
    have hm2 := wreathIndChar_mem_twoPowConstit (m := 5) (i := 11) (j := 11) hlr
      hgs hg₂ hgs2 hcs hc₂ hds hd₂
    have hm3 := wreathIndChar_mem_twoPowConstit (m := 5) (i := 11) (j := 11) hlr
      hgs hg₃ hgs3 hcs hc₃ hds hd₃
    refine three_le_natCard_of_three_max (twoPowConstit_finite 6 _ 23) hm1 hm2 hm3 ?_ ?_ ?_
    · intro h; rcases (wreathIndChar_sub_eq_iff_max hgs hg₁ hgs hg₂).mp h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hg12 h'
      · exact hgs2 h'
    · intro h; rcases (wreathIndChar_sub_eq_iff_max hgs hg₁ hgs hg₃).mp h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hg13 h'
      · exact hgs3 h'
    · intro h; rcases (wreathIndChar_sub_eq_iff_max hgs hg₂ hgs hg₃).mp h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hg23 h'
      · exact hgs3 h'
  have hall3 : ∀ lam ∈ hookBox (2 ^ 6) 51,
      3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow 6) lam 23) := by
    intro lam hlam
    by_cases h50 : lam ∈ hookBox (2 ^ 6) 50
    · have hmemD : Equiv.cast (congrArg Nat.Partition (two_pow_succ_eq_add_max 5)) lam ∈
          hookDiamond (hookBox (2 ^ 5) 25) (hookBox (2 ^ 5) 25) := by
        rw [hookBox_hookDiamond_eq_nat (by decide) (by decide) (by decide) (by decide),
          cast_mem_hookBox_iff (two_pow_succ_eq_add_max 5)]
        exact h50
      obtain ⟨⟨μ₁, hμ₁, μ₂, hμ₂, hlr⟩, _⟩ := mem_hookDiamond_iff.mp hmemD
      have ht5 : hookThresholdTwoPow 5 11 = 26 :=
        hookThresholdTwoPow_eq_of_eq (by decide) (sylowTwoPow 5) (by decide) (by decide) hH5
      have h1 := (hookThresholdTwoPow_spec (n := 5) (k := 11) (by decide)).2.2.2.2 (by decide) μ₁
        (by rwa [ht5])
      have h2 := (hookThresholdTwoPow_spec (n := 5) (k := 11) (by decide)).2.2.2.2 (by decide) μ₂
        (by rwa [ht5])
      exact three_le_natCard_sylowTwoPow_of_two_three (m := 5) (w := 11) hlr.ne'
        (le_trans (by decide) h1) h2
    · obtain ⟨x, hx, rfl⟩ :=
        (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp (mem_hookBox_iff.mp hlam).2
      have hxb := (hookPartition_mem_hookBox_iff hx).mp hlam
      have hxnb : ¬ (2 ^ 6 - 50 ≤ x ∧ x + 1 ≤ 50) := fun hc ↦
        h50 ((hookPartition_mem_hookBox_iff hx).mpr hc)
      rcases (by omega : x = 13 ∨ x = 50) with rfl | rfl
      · exact h51_3
      · rw [show hookPartition (2 ^ 6) 50 = (hookPartition (2 ^ 6) 13).conjugate by
          rw [hookPartition_conjugate (by decide)]; congr 1,
          natCard_sylowConstituentsOfTwoPowDeg_conjugate]
        exact h51_3
  have hsub : hookDegreeSet (sylowTwoPow 6) 23 ⊆ hookBox (2 ^ 6) 51 := by
    intro lam hlam
    have hcontra : ∀ lam' : (2 ^ 6).Partition,
        lam' ∈ hookDegreeSet (sylowTwoPow 6) 23 →
        52 ≤ (YoungDiagram.ofPartition lam').rowLen 0 → False := by
      intro lam' hlam' hrow
      obtain ⟨φ, hφ⟩ := ((mem_hookDegreeSet_iff_nonempty (sylowTwoPow 6)).mp hlam').2
      obtain ⟨γ, δ, _, _, hne, _, μ₁, hμ₁, μ₂, hμ₂, hlr, hγm, hδm⟩ :=
        maxDeg_sylowTwoPow_decomp (m := 5) (by decide) hlam'.1 hφ
      have hμ₁_box : μ₁ ∈ hookBox (2 ^ 5) 26 := by
        rw [← hH5]; exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow 5)).mpr ⟨hμ₁, ⟨_, hγm⟩⟩
      have hμ₂_box : μ₂ ∈ hookBox (2 ^ 5) 26 := by
        rw [← hH5]; exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow 5)).mpr ⟨hμ₂, ⟨_, hδm⟩⟩
      have hrow_le := rowLen_zero_le_add_of_littlewoodRichardsonCoeff_ne_zero hlr
      rw [rowLen_ofPartition_cast_max (two_pow_succ_eq_add_max 5) _ 0] at hrow_le
      have hr₁ := (mem_hookBox_iff.mp hμ₁_box).1.1
      have hr₂ := (mem_hookBox_iff.mp hμ₂_box).1.1
      have hm1 : μ₁ = hookPartition (2 ^ 5) 6 := by
        obtain ⟨u, hu, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₁
        rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at hr₁ hrow_le; congr 1; omega
      have hm2 : μ₂ = hookPartition (2 ^ 5) 6 := by
        obtain ⟨u, hu, rfl⟩ := (mem_hookPartitions_iff_exists_hookPartition (by decide)).mp hμ₂
        rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hu] at hr₂ hrow_le; congr 1; omega
      rw [hm1, alphaTwoPow_five, hS5_6, Set.mem_singleton_iff] at hγm
      rw [hm2, alphaTwoPow_five, hS5_6, Set.mem_singleton_iff] at hδm
      exact hne (comp_sylowTwoPowMulEquiv_symm_inj_max (hγm.trans hδm.symm))
    by_contra hnot
    have hbox_not : ¬ ((YoungDiagram.ofPartition lam).rowLen 0 ≤ 51 ∧
        (YoungDiagram.ofPartition lam).colLen 0 ≤ 51) := fun hc ↦
      hnot (mem_hookBox_iff.mpr ⟨hc, hlam.1⟩)
    rcases not_and_or.mp hbox_not with hrow | hcol
    · exact hcontra lam hlam (by omega)
    · refine hcontra lam.conjugate ((conj_mem_hookDegreeSet_iff _ _).mpr hlam) ?_
      rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]; omega
  refine ⟨Set.Subset.antisymm hsub fun lam hlam ↦ ?_, hall3⟩
  exact (mem_hookDegreeSet_iff_natCard_pos (sylowTwoPow 6)).mpr
    ⟨(mem_hookBox_iff.mp hlam).2, lt_of_lt_of_le (by decide) (hall3 lam hlam)⟩

/-! ### Section 3: Proposition 5.13 (`prop: bound_2power`) -/

private theorem prop_bound_twoPow_ge_six {n : ℕ} (hn : 6 ≤ n) :
    hookDegreeSet (sylowTwoPow n) (alphaTwoPow n) = hookBox (2 ^ n) (tauBound n) ∧
    ∀ lam ∈ hookBox (2 ^ n) (tauBound n),
      3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow n) lam (alphaTwoPow n)) := by
  refine Nat.le_induction ?_ ?_ n hn
  · rw [alphaTwoPow_six, tauBound_six]; exact base_case_six
  · intro m hm ih
    obtain ⟨ih_eq, ih_three⟩ := ih
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := two_pow_succ_eq_add_max m
    have hα : alphaTwoPow (m + 1) = 2 * alphaTwoPow m + 1 :=
      alphaTwoPow_succ_of_three_le (by omega)
    have hτ : tauBound (m + 1) = 2 * tauBound m := tauBound_succ_of_six_le hm
    have hlo := pow_lt_two_mul_tauBound m
    have hhi := tauBound_le_pow m
    have hthree : ∀ lam ∈ hookBox (2 ^ (m + 1)) (tauBound (m + 1)),
        3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg (sylowTwoPow (m + 1)) lam
          (alphaTwoPow (m + 1))) := by
      intro lam hlam
      have hmemD : Equiv.cast (congrArg Nat.Partition hpow) lam ∈
          hookDiamond (hookBox (2 ^ m) (tauBound m)) (hookBox (2 ^ m) (tauBound m)) := by
        rw [hookBox_hookDiamond_eq_nat hlo hhi hlo hhi, cast_mem_hookBox_iff hpow,
          ← two_mul, ← hτ]
        exact hlam
      obtain ⟨⟨μ₁, hμ₁, μ₂, hμ₂, hlr⟩, _⟩ := mem_hookDiamond_iff.mp hmemD
      rw [hα, two_mul]
      exact three_le_natCard_sylowTwoPow_of_two_three (m := m) (w := alphaTwoPow m)
        hlr.ne' (le_trans (by decide) (ih_three μ₁ hμ₁)) (ih_three μ₂ hμ₂)
    have hsub : hookDegreeSet (sylowTwoPow (m + 1)) (alphaTwoPow (m + 1)) ⊆
        hookBox (2 ^ (m + 1)) (tauBound (m + 1)) := by
      intro lam hlam
      obtain ⟨φ, hφ⟩ := ((mem_hookDegreeSet_iff_nonempty (sylowTwoPow (m + 1))).mp hlam).2
      obtain ⟨_, _, _, _, _, _, μ₁, hμ₁, μ₂, hμ₂, hlr, hγm, hδm⟩ :=
        maxDeg_sylowTwoPow_decomp (m := m) (by omega) hlam.1 hφ
      have hμ₁_box : μ₁ ∈ hookBox (2 ^ m) (tauBound m) := by
        rw [← ih_eq]
        exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow m)).mpr ⟨hμ₁, ⟨_, hγm⟩⟩
      have hμ₂_box : μ₂ ∈ hookBox (2 ^ m) (tauBound m) := by
        rw [← ih_eq]
        exact (mem_hookDegreeSet_iff_nonempty (sylowTwoPow m)).mpr ⟨hμ₂, ⟨_, hδm⟩⟩
      have hmemD : Equiv.cast (congrArg Nat.Partition hpow) lam ∈
          hookDiamond (hookBox (2 ^ m) (tauBound m)) (hookBox (2 ^ m) (tauBound m)) :=
        mem_hookDiamond_iff.mpr ⟨⟨μ₁, hμ₁_box, μ₂, hμ₂_box, Nat.pos_of_ne_zero hlr⟩,
          (cast_mem_hookPartitions_iff hpow).mpr hlam.1⟩
      rw [hookBox_hookDiamond_eq_nat hlo hhi hlo hhi, cast_mem_hookBox_iff hpow,
        ← two_mul, ← hτ] at hmemD
      exact hmemD
    refine ⟨Set.Subset.antisymm hsub fun lam hlam ↦ ?_, hthree⟩
    exact (mem_hookDegreeSet_iff_natCard_pos (sylowTwoPow (m + 1))).mpr
      ⟨(mem_hookBox_iff.mp hlam).2, lt_of_lt_of_le (by decide) (hthree lam hlam)⟩

/-- **Proposition 5.13, set form** (`prop: bound_2power`, `main.tex:690–709`): for every
$n \in \mathbb{N}$ and every Sylow $2$-subgroup $P$ of $\mathfrak{S}_{2^n}$,
$\mathcal{H}_{2^n}^{\alpha_{2^n}} = \bar{\mathcal{B}}_{2^n}(\tau_n)$. -/
theorem hookDegreeSet_twoPow_alphaTwoPow (n : ℕ) (P : Sylow 2 (Equiv.Perm (Fin (2 ^ n)))) :
    hookDegreeSet P (alphaTwoPow n) = hookBox (2 ^ n) (tauBound n) := by
  rw [hookDegreeSet_eq P (sylowTwoPow n)]
  match n with
  | 0 => exact hookDegreeSet_zero (by decide) _
  | 1 => exact hookDegreeSet_zero (by decide) _
  | 2 => exact hookDegreeSet_four_one _
  | 3 => exact hookDegreeSet_eight_two _
  | 4 => exact base_case_four.1
  | 5 => exact base_case_five.1
  | k + 6 => exact (prop_bound_twoPow_ge_six (by omega)).1

/-- **Proposition 5.13, threshold equality** (`prop: bound_2power`, `main.tex:690–709`): for every
$n \in \mathbb{N}$, $T_{2^n}^{\alpha_{2^n}} = t_n^{\alpha_{2^n}} = \tau_n$. -/
theorem hookThresholdTwoPow_alphaTwoPow (n : ℕ) :
    hookThresholdTwoPow n (alphaTwoPow n) = tauBound n :=
  hookThresholdTwoPow_eq_of_eq le_rfl (sylowTwoPow n) (pow_lt_two_mul_tauBound n)
    (tauBound_le_pow n) (hookDegreeSet_twoPow_alphaTwoPow n (sylowTwoPow n))

/-- **Proposition 5.13, `hookThreshold` form**: for every $n \in \mathbb{N}$,
$T_{2^n}^{\alpha_{2^n}} = \tau_n$. -/
theorem hookThreshold_twoPow_alphaTwoPow (n : ℕ) :
    hookThreshold (2 ^ n) (alphaTwoPow n) = tauBound n := by
  rw [hookThreshold_twoPow le_rfl, hookThresholdTwoPow_alphaTwoPow]

/-- **Proposition 5.13, multiplicity clause** (`prop: bound_2power`, `main.tex:690–709`): for
every $n \ge 6$, every Sylow $2$-subgroup $P$ of $\mathfrak{S}_{2^n}$, and every
$\lambda \in \mathcal{H}_{2^n}^{\alpha_{2^n}}$, $\chi^\lambda \downarrow_P$ admits at least three
distinct irreducible constituents of maximal degree $2^{\alpha_{2^n}}$. -/
theorem three_le_natCard_alphaTwoPow_of_six_le {n : ℕ} (hn : 6 ≤ n)
    (P : Sylow 2 (Equiv.Perm (Fin (2 ^ n)))) {lam : (2 ^ n).Partition}
    (hlam : lam ∈ hookDegreeSet P (alphaTwoPow n)) :
    3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg P lam (alphaTwoPow n)) := by
  rw [hookDegreeSet_twoPow_alphaTwoPow] at hlam
  rw [natCard_sylowConstituentsOfTwoPowDeg_eq P (sylowTwoPow n)]
  exact (prop_bound_twoPow_ge_six hn).2 lam hlam

/-! ### Section 4: Proposition 5.14 (`prop: bound_n`) -/

private theorem one_le_of_sum_twoPow {n r : ℕ} (hn : 1 ≤ n) {e : Fin r → ℕ}
    (hsum : ∑ i, 2 ^ e i = n) : 1 ≤ r := by
  by_contra hr0
  have hr' : r = 0 := by omega
  subst hr'; simp at hsum; omega

/-- **Proposition 5.14, set form** (`prop: bound_n`, `main.tex:713–721`): for every $n \ge 1$
with binary expansion $n = \sum_{i=1}^r 2^{e_i}$ ($e$ strictly decreasing) and every Sylow
$2$-subgroup $P$ of $\mathfrak{S}_n$,
$\mathcal{H}_n^{\alpha_n} = \bar{\mathcal{B}}_n(\sum_{i=1}^r \tau_{e_i})$. -/
theorem hookDegreeSet_alphaNat_eq_hookBox_sum_tauBound {n r : ℕ} (hn : 1 ≤ n)
    {e : Fin r → ℕ} (he : StrictAnti e) (hsum : ∑ i, 2 ^ e i = n)
    (P : Sylow 2 (Equiv.Perm (Fin n))) :
    hookDegreeSet P (alphaNat n) = hookBox n (∑ i, tauBound (e i)) := by
  have hr : 1 ≤ r := one_le_of_sum_twoPow hn hsum
  have hα : alphaNat n = ∑ i, alphaTwoPow (e i) := alphaNat_eq_sum_of_strictAnti he hsum
  have hsub1 : hookBox n (∑ i, tauBound (e i)) ⊆ hookDegreeSet P (alphaNat n) := by
    calc hookBox n (∑ i, tauBound (e i))
        = multiHookDiamond (fun i ↦ 2 ^ e i) hsum (fun i ↦ hookBox (2 ^ e i) (tauBound (e i))) :=
          (multiHookDiamond_hookBox_eq hr (fun i ↦ 2 ^ e i) hsum (fun i ↦ tauBound (e i))
            (fun i ↦ pow_lt_two_mul_tauBound (e i)) (fun i ↦ tauBound_le_pow (e i))).symm
      _ = multiHookDiamond (fun i ↦ 2 ^ e i) hsum
            (fun i ↦ hookDegreeSet (sylowTwoPow (e i)) (alphaTwoPow (e i))) := by
          congr 1; funext i; exact (hookDegreeSet_twoPow_alphaTwoPow (e i) _).symm
      _ ⊆ hookDegreeSet P (∑ i, alphaTwoPow (e i)) :=
          multiHookDiamond_hookDegreeSet_subset e he hsum P (fun i ↦ sylowTwoPow (e i))
            (fun i ↦ alphaTwoPow (e i))
      _ = hookDegreeSet P (alphaNat n) := by rw [hα]
  have hsub2 : hookDegreeSet P (alphaNat n) ⊆ hookBox n (∑ i, tauBound (e i)) := by
    rw [hookDegreeSet_eq P (binarySylow n)]
    have hlist : List.ofFn e = binaryExponents n := binaryExponents_eq_iff.mpr ⟨he, hsum⟩
    have hr_len : r = (binaryExponents n).length := by
      simpa [List.length_ofFn] using congrArg List.length hlist
    have hsum_tau : ∑ i : Fin (binaryExponents n).length,
        tauBound ((binaryExponents n).get i) = ∑ i, tauBound (e i) := by
      subst hr_len
      refine Finset.sum_congr rfl fun i _ ↦ congrArg tauBound ?_
      have hi : (List.ofFn e)[i.1] = (binaryExponents n)[i.1] := by simp [hlist]
      simpa using hi.symm
    rw [← hsum_tau]
    let e' : Fin (binaryExponents n).length → ℕ := fun i ↦ (binaryExponents n).get i
    have hsum_e' : ∑ i, 2 ^ e' i = n := sum_two_pow_binaryExponents n
    have hlen' : 1 ≤ (binaryExponents n).length := by omega
    let _ : Fintype (binarySylowSubgroup n) := Fintype.ofFinite _
    let _ : ∀ i : Fin (binaryExponents n).length,
        Fintype (sylowTwoPowSubgroup (e' i)) := fun _ ↦ Fintype.ofFinite _
    intro lam hlam
    obtain ⟨hhook, φ', hφ'const, hφ'deg⟩ := mem_hookDegreeSet_binarySylow_iff.mp hlam
    obtain ⟨φ, hφirr, hφeq⟩ := mem_irreducibleCharacters_binarySylowGroup_iff.mp <|
      comp_mem_irreducibleCharacters_of_mulEquiv (binarySylowMulEquiv n)
        (TauCeti.irreducibleConstituents_subset_irreducibleCharacters _ hφ'const)
    have hφprod : ((fun g : binarySylowGroup n ↦ ∏ i, φ i (g i)) ∘
        (binarySylowMulEquiv n).symm) = φ' := funext fun y ↦ by
      simpa using (congrFun hφeq ((binarySylowMulEquiv n).symm y)).symm
    obtain ⟨mu, hmu_hook, hlr, hmu_const⟩ :=
      (prodChar_mem_irreducibleConstituents_binarySylow_hook_iff hhook hφirr).mp
        (hφprod.symm ▸ hφ'const)
    choose j hjle hjd using fun i : Fin (binaryExponents n).length ↦
      eq_two_pow_of_mem_irr_sylowTwoPowGroup (hφirr i)
    have hjsum : ∑ i, j i = ∑ i, alphaTwoPow (e' i) := by
      have h1 : (φ' ∘ binarySylowMulEquiv n) 1 = (2 ^ alphaNat n : ℂ) := by simpa using hφ'deg
      rw [congrFun hφeq 1,
        Finset.prod_congr rfl fun i _ ↦ by change φ i 1 = _; exact hjd i] at h1
      have hpow_eq : (2 ^ (∑ i, j i) : ℂ) = (2 ^ alphaNat n : ℂ) := by
        rw [← Finset.prod_pow_eq_pow_sum]; simpa using h1
      exact (eq_of_two_pow_cast_eq_max hpow_eq).trans (alphaNat_def n)
    have hjeq : ∀ i, j i = alphaTwoPow (e' i) := fun i ↦ by
      by_contra hne
      have hlt : j i < alphaTwoPow (e' i) := lt_of_le_of_ne (hjle i) hne
      have hsum_lt : ∑ m, j m < ∑ m, alphaTwoPow (e' m) :=
        Finset.sum_lt_sum (fun m _ ↦ hjle m) ⟨i, Finset.mem_univ i, hlt⟩
      omega
    have hmu_box : ∀ i, mu i ∈ hookBox (2 ^ e' i) (tauBound (e' i)) := fun i ↦ by
      rw [← hookDegreeSet_twoPow_alphaTwoPow (e' i) (sylowTwoPow (e' i))]
      exact mem_hookDegreeSet_sylowTwoPow_iff.mpr
        ⟨hmu_hook i, _, hmu_const i, by simpa [hjeq i] using hjd i⟩
    have hlam_D : lam ∈ multiHookDiamond (fun i ↦ 2 ^ e' i) hsum_e'
        (fun i ↦ hookBox (2 ^ e' i) (tauBound (e' i))) :=
      mem_multiHookDiamond_iff.mpr ⟨⟨mu, hmu_box, Nat.pos_of_ne_zero hlr⟩, hhook⟩
    rwa [multiHookDiamond_hookBox_eq hlen' (fun i ↦ 2 ^ e' i) hsum_e'
      (fun i ↦ tauBound (e' i)) (fun i ↦ pow_lt_two_mul_tauBound (e' i))
      (fun i ↦ tauBound_le_pow (e' i))] at hlam_D
  exact Set.Subset.antisymm hsub2 hsub1

/-- **Proposition 5.14** (`prop: bound_n`, `main.tex:713–721`): for every $n \ge 1$ with binary
expansion $n = \sum_{i=1}^r 2^{e_i}$ ($e$ strictly decreasing),
$T_n^{\alpha_n} = \sum_{i=1}^r \tau_{e_i}$. -/
theorem hookThreshold_alphaNat_eq_sum_tauBound {n r : ℕ} (hn : 1 ≤ n)
    {e : Fin r → ℕ} (he : StrictAnti e) (hsum : ∑ i, 2 ^ e i = n) :
    hookThreshold n (alphaNat n) = ∑ i, tauBound (e i) := by
  have hr : 1 ≤ r := one_le_of_sum_twoPow hn hsum
  have hlo : n < 2 * ∑ i, tauBound (e i) := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i _ ↦ pow_lt_two_mul_tauBound (e i))
  have hhi : ∑ i, tauBound (e i) ≤ n := by
    rw [← hsum]; exact Finset.sum_le_sum fun i _ ↦ tauBound_le_pow (e i)
  exact hookThreshold_eq_of_eq hn le_rfl (binarySylow n) hlo hhi
    (hookDegreeSet_alphaNat_eq_hookBox_sum_tauBound hn he hsum (binarySylow n))

/-! ### Section 5: Observation 5.15 (`main.tex:723–731`) -/

/-- **Observation 5.15, inclusion** (`main.tex:723–725`): for every $n \ge 1$, every Sylow
$2$-subgroup $P$ of $\mathfrak{S}_n$, and every $k \in [0, \alpha_n]$,
$\bar{\mathcal{B}}_n(T_n^{\alpha_n}) = \mathcal{H}_n^{\alpha_n} \subseteq \mathcal{H}_n^k$. -/
theorem hookBox_hookThreshold_alphaNat_subset {n k : ℕ} (hn : 1 ≤ n)
    (P : Sylow 2 (Equiv.Perm (Fin n))) (hk : k ≤ alphaNat n) :
    hookBox n (hookThreshold n (alphaNat n)) = hookDegreeSet P (alphaNat n) ∧
      hookDegreeSet P (alphaNat n) ⊆ hookDegreeSet P k := by
  refine ⟨?_, hookDegreeSet_antitone P hk⟩
  rw [hookDegreeSet_eq P (binarySylow n), (hookThreshold_spec hn le_rfl).2.2.1]

/-- Exact cardinality formula $|\mathcal{H}_n^{\alpha_n}| = \sum_i (2 \tau_{e_i} - 2^{e_i})$
along the binary expansion of $n \ge 1$. -/
theorem natCard_hookDegreeSet_alphaNat_eq_sum {n r : ℕ} (hn : 1 ≤ n)
    {e : Fin r → ℕ} (he : StrictAnti e) (hsum : ∑ i, 2 ^ e i = n)
    (P : Sylow 2 (Equiv.Perm (Fin n))) :
    Nat.card (hookDegreeSet P (alphaNat n)) = ∑ i, (2 * tauBound (e i) - 2 ^ e i) := by
  have hr : 1 ≤ r := one_le_of_sum_twoPow hn hsum
  have hlo : n < 2 * ∑ i, tauBound (e i) := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i _ ↦ pow_lt_two_mul_tauBound (e i))
  have hhi : ∑ i, tauBound (e i) ≤ n := by
    rw [← hsum]; exact Finset.sum_le_sum fun i _ ↦ tauBound_le_pow (e i)
  rw [hookDegreeSet_alphaNat_eq_hookBox_sum_tauBound hn he hsum P, natCard_hookBox hlo hhi]
  have hadd : (∑ i, (2 * tauBound (e i) - 2 ^ e i)) + n = 2 * ∑ i, tauBound (e i) := by
    rw [← hsum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := pow_lt_two_mul_tauBound (e i); omega
  omega

/-- **Observation 5.15, weak majority** (`main.tex:726`): for every $n \ge 1$ and every Sylow
$2$-subgroup $P$ of $\mathfrak{S}_n$, at least half of all hook partitions of $n$ lie in
$\mathcal{H}_n^{\alpha_n}$: $|\mathcal{H}(n)| \le 2 |\mathcal{H}_n^{\alpha_n}|$. -/
theorem natCard_hookPartitions_le_two_mul_hookDegreeSet_alphaNat {n : ℕ} (hn : 1 ≤ n)
    (P : Sylow 2 (Equiv.Perm (Fin n))) :
    Nat.card (hookPartitions n) ≤ 2 * Nat.card (hookDegreeSet P (alphaNat n)) := by
  let e : Fin (binaryExponents n).length → ℕ := fun i ↦ (binaryExponents n).get i
  have hsum : ∑ i, 2 ^ e i = n := sum_two_pow_binaryExponents n
  have he : StrictAnti e := fun i j hij ↦
    List.pairwise_iff_get.mp (binaryExponents_sorted_gt n) i j hij
  rw [natCard_hookPartitions hn, natCard_hookDegreeSet_alphaNat_eq_sum hn he hsum P,
    Finset.mul_sum]
  calc n = ∑ i, 2 ^ e i := hsum.symm
    _ ≤ ∑ i, 2 * (2 * tauBound (e i) - 2 ^ e i) :=
      Finset.sum_le_sum fun i _ ↦ two_mul_tauBound_sub_pow_ge (e i)

/-- **Observation 5.15, strict majority** (`main.tex:726`): for every $n \ge 1$ with $n \ne 4$
and every Sylow $2$-subgroup $P$ of $\mathfrak{S}_n$, strictly more than half of all hook
partitions of $n$ lie in $\mathcal{H}_n^{\alpha_n}$:
$|\mathcal{H}(n)| < 2 |\mathcal{H}_n^{\alpha_n}|$. -/
theorem natCard_hookPartitions_lt_two_mul_hookDegreeSet_alphaNat {n : ℕ} (hn : 1 ≤ n)
    (hn4 : n ≠ 4) (P : Sylow 2 (Equiv.Perm (Fin n))) :
    Nat.card (hookPartitions n) < 2 * Nat.card (hookDegreeSet P (alphaNat n)) := by
  let e : Fin (binaryExponents n).length → ℕ := fun i ↦ (binaryExponents n).get i
  have hsum : ∑ i, 2 ^ e i = n := sum_two_pow_binaryExponents n
  have he : StrictAnti e := fun i j hij ↦
    List.pairwise_iff_get.mp (binaryExponents_sorted_gt n) i j hij
  have hlen : 1 ≤ (binaryExponents n).length := by
    by_contra h0
    have hnil : binaryExponents n = [] := List.eq_nil_of_length_eq_zero (by omega)
    have := binaryExponents_eq_nil_iff.mp hnil; omega
  have hex_ne2 : ∃ i : Fin (binaryExponents n).length, e i ≠ 2 := by
    by_contra hall; push Not at hall
    have hlen1 : (binaryExponents n).length = 1 := by
      by_contra hne1
      have h2 : 2 ≤ (binaryExponents n).length := by omega
      have hlt : e ⟨1, by omega⟩ < e ⟨0, by omega⟩ :=
        he (Fin.mk_lt_mk.mpr (by decide : 0 < 1))
      rw [hall ⟨0, by omega⟩, hall ⟨1, by omega⟩] at hlt; exact lt_irrefl 2 hlt
    have h4 : n = 4 := by
      calc n = ∑ i, 2 ^ e i := hsum.symm
        _ = 2 ^ e ⟨0, by omega⟩ := by
            have huniv : (Finset.univ : Finset (Fin (binaryExponents n).length)) =
                {⟨0, by omega⟩} := by ext x; simp [Fin.ext_iff]; omega
            rw [huniv, Finset.sum_singleton]
        _ = 4 := by rw [hall ⟨0, by omega⟩]; decide
    exact hn4 h4
  obtain ⟨i₀, hi₀⟩ := hex_ne2
  rw [natCard_hookPartitions hn, natCard_hookDegreeSet_alphaNat_eq_sum hn he hsum P,
    Finset.mul_sum]
  calc n = ∑ i, 2 ^ e i := hsum.symm
    _ < ∑ i, 2 * (2 * tauBound (e i) - 2 ^ e i) :=
      Finset.sum_lt_sum (fun i _ ↦ two_mul_tauBound_sub_pow_ge (e i))
        ⟨i₀, Finset.mem_univ i₀, two_mul_tauBound_sub_pow_gt hi₀⟩

/-- Sharp boundary case of Observation 5.15 at $n = 4$: $|\mathcal{H}(4)| = 4 =
2 |\mathcal{H}_4^{\alpha_4}|$. -/
theorem natCard_hookPartitions_eq_two_mul_hookDegreeSet_four
    (P : Sylow 2 (Equiv.Perm (Fin 4))) :
    Nat.card (hookPartitions 4) = 2 * Nat.card (hookDegreeSet P (alphaNat 4)) := by
  have hα4 : alphaNat 4 = 1 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, alphaNat_twoPow, alphaTwoPow_two]
  rw [natCard_hookPartitions (by decide), hα4, hookDegreeSet_four_one P,
    natCard_hookBox (by decide) (by decide)]

/-! ### Section 6: Non-Vacuity Witnesses on Concrete Symmetric Groups -/

/-- Non-vacuity witness for Proposition 5.14 and Observation 5.15 at $n = 12 = 2^3 + 2^2$:
$\alpha_{12} = 3$, $T_{12}^3 = \tau_3 + \tau_2 = 10$, $|\mathcal{H}_{12}^3| = 8$, and
$|\mathcal{H}(12)| = 12 < 16 = 2 |\mathcal{H}_{12}^3|$. -/
theorem witness_twelve (P : Sylow 2 (Equiv.Perm (Fin 12))) :
    alphaNat 12 = 3 ∧
      hookThreshold 12 3 = 10 ∧
      hookDegreeSet P 3 = hookBox 12 10 ∧
      Nat.card (hookDegreeSet P 3) = 8 ∧
      Nat.card (hookPartitions 12) < 2 * Nat.card (hookDegreeSet P 3) := by
  let e : Fin 2 → ℕ := ![3, 2]
  have he : StrictAnti e := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [e]
  have hsum : ∑ i : Fin 2, 2 ^ e i = 12 := by simp [Fin.sum_univ_two, e]
  have hα : alphaNat 12 = 3 := by
    rw [alphaNat_eq_sum_of_strictAnti he hsum]; simp [Fin.sum_univ_two, e]
  have hT : hookThreshold 12 3 = 10 := by
    rw [← hα, hookThreshold_alphaNat_eq_sum_tauBound (by decide) he hsum]
    simp [Fin.sum_univ_two, e]
  have hH : hookDegreeSet P 3 = hookBox 12 10 := by
    rw [← hα, hookDegreeSet_alphaNat_eq_hookBox_sum_tauBound (by decide) he hsum P]
    simp [Fin.sum_univ_two, e]
  refine ⟨hα, hT, hH, ?_, ?_⟩
  · rw [hH, natCard_hookBox (by decide) (by decide)]
  · rw [← hα]
    exact natCard_hookPartitions_lt_two_mul_hookDegreeSet_alphaNat (by decide) (by decide) P

/-- Non-vacuity witness for Proposition 5.13 at $n = 6$ ($2^6 = 64$):
$\alpha_{64} = 23$, $T_{64}^{23} = 51$, and $(51, 1^{13}) \in \mathcal{H}_{64}^{23}$ has at least
three distinct irreducible constituents of degree $2^{23}$ in $\chi^{(51,1^{13})} \downarrow_P$. -/
theorem witness_sixtyFour (P : Sylow 2 (Equiv.Perm (Fin 64))) :
    alphaTwoPow 6 = 23 ∧
      hookThreshold 64 23 = 51 ∧
      hookPartition 64 13 ∈ hookDegreeSet P 23 ∧
      3 ≤ Nat.card (sylowConstituentsOfTwoPowDeg P (hookPartition 64 13) 23) := by
  have hH : hookDegreeSet P 23 = hookBox 64 51 :=
    hookDegreeSet_twoPow_alphaTwoPow 6 P
  have hmem : hookPartition 64 13 ∈ hookDegreeSet P 23 := by
    rw [hH]
    exact (hookPartition_mem_hookBox_iff (by decide)).mpr (by decide)
  exact ⟨rfl, hookThreshold_twoPow_alphaTwoPow 6, hmem,
    three_le_natCard_alphaTwoPow_of_six_le (n := 6) le_rfl P hmem⟩

end Papers.arxiv_2301_07580
