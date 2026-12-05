module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amor Fahem, Aref Jeribi, Najib Kaddachi,
   "On existence theorems of a functional differential equations in partially ordered Banach
   algebras", arXiv:2301.03336v1, https://arxiv.org/abs/2301.03336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03336.AuxiliaryFixedPoints

/-!
# Reformulated Dhage Hybrid Fixed-Point Theorems in Partially Ordered Banach Algebras

This module proves the two main fixed-point theorems of Section 3 of Fahem, Jeribi, and Kaddachi
(`arXiv:2301.03336v1`) for the operator equation
$$x = A x \cdot B x + C x$$
in a partially ordered Banach algebra $(E, \le, \|\cdot\|)$:

- **Theorem 3.1**: Fixed-point existence in $S$ when $A, C$ are partially nonlinear
  $\mathcal{D}$-Lipschitzian on $E$, $B$ is continuous, bounded, and partially compact on $S$, and
  every pair of elements in $E$ admits a common upper or lower bound
  (`exists_fixedPoint_mul_add_of_partiallyCompact`).
- **Theorem 3.2**: Fixed-point existence in $S$ when $A, B, C$ act on $S$, $B$ is
  bounded and partially completely continuous on $S$, and the nonlinear quotient inverse
  $\left(\frac{I - C}{A}\right)^{-1}$ exists on $B(S)$ into $S$ and is nondecreasing
  (`exists_fixedPoint_mul_add_of_inverse`).

## Main declarations

- `Papers.arxiv_2301_03336.IsChainContinuousOn`,
  `Papers.arxiv_2301_03336.exists_fixedPoint_of_isPartiallyCompact_of_isOrderRegular`,
  `Papers.arxiv_2301_03336.exists_fixedPoint_of_isPartiallyCompact_of_orderClosed`:
  chain continuity and variants of Theorem 2.2 under order regularity and
  order-closed topology.
- `Papers.arxiv_2301_03336.exists_fixedPoint_mul_add_of_partiallyCompact`: Theorem 3.1.
- `Papers.arxiv_2301_03336.exists_fixedPoint_mul_add_of_inverse`,
  `Papers.arxiv_2301_03336.exists_fixedPoint_mul_add_of_inverse_of_orderClosed`: Theorem 3.2 and
  its `OrderClosedTopology` specialization.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2301.03336v1`):

- Theorem 3.1: `exists_fixedPoint_mul_add_of_partiallyCompact`.
- Theorem 3.2: `exists_fixedPoint_mul_add_of_inverse` (and its
  `OrderClosedTopology` specialization `exists_fixedPoint_mul_add_of_inverse_of_orderClosed`).

## Formalization notes

- In Theorem 3.1 (`\label{t1}`, `main.tex:421`), the displayed constant is written $M = \|B(E)\|$
  even though $B$ has domain $S$; both the proof and
  `exists_fixedPoint_mul_add_of_partiallyCompact` take $M = \|B(S)\|$ over the domain $S$ of $B$.
- In Theorem 3.2 (`\label{t2}`, `main.tex:488`), the statement writes compatibility in every
  compact chain of $S$, whereas the proof (`main.tex:554`) applies Theorem 2.2
  requiring order-norm compatibility on $S$ (`IsOrderNormCompatibleOn S`). Accordingly,
  `exists_fixedPoint_mul_add_of_inverse` takes `IsOrderRegular E` and
  `IsOrderNormCompatibleOn S` (and `exists_fixedPoint_mul_add_of_inverse_of_orderClosed` provides
  the `OrderClosedTopology` specialization); see `Papers/arxiv_2301_03336/README.md` and
  `Papers/arxiv_2301_03336/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2301_03336

open Set Filter Metric Bornology Topology Dynamics

section SharedHelpers

variable {E : Type*} [NormedAddCommGroup E] [PartialOrder E]

/-- An operator `T` is *chain-continuous* on `S` if its restriction to every chain `C ⊆ S` is
continuous. -/
@[expose] def IsChainContinuousOn (T : E → E) (S : Set E) : Prop :=
  ∀ C ⊆ S, IsChain (· ≤ ·) C → ContinuousOn T C

/-- Every partially continuous operator is chain-continuous. -/
theorem IsPartiallyContinuousOn.isChainContinuousOn {T : E → E} {S : Set E}
    (hT : IsPartiallyContinuousOn T S) : IsChainContinuousOn T S :=
  fun _ hCS hC ↦ hT.continuousOn_of_isChain hCS hC

/-- Variant of Theorem 2.2 for an order-regular space `E`: continuity of `T`
along chains in `S` suffices in place of full continuity on `S`. -/
theorem exists_fixedPoint_of_isPartiallyCompact_of_isOrderRegular {T : E → E} {S : Set E}
    (hclosed : IsClosed S) (hreg : IsOrderRegular E) (hmaps : MapsTo T S S)
    (hmono : MonotoneOn T S) (hcomp : IsPartiallyCompactOn T S)
    (hccont : IsChainContinuousOn T S) (hcompat : IsOrderNormCompatibleOn S)
    {x₀ : E} (hx₀ : x₀ ∈ S) (h₀ : x₀ ≤ T x₀ ∨ T x₀ ≤ x₀) :
    ∃ xStar ∈ S, T xStar = xStar := by
  let u : ℕ → E := fun n ↦ (T^[n]) x₀
  have huS : ∀ n, u n ∈ S := iterate_mem_of_mapsTo hmaps hx₀
  have horb := isChain_orbit_of_comparable hmaps hmono hx₀ h₀
  have hO_sub : range u ⊆ S := range_subset_iff.2 huS
  have hcl_comp : IsCompact (closure (T '' range u)) := hcomp (range u) hO_sub horb.1
  have hmem_cl : ∀ n, u (n + 1) ∈ closure (T '' range u) := fun n ↦
    subset_closure ⟨u n, ⟨n, rfl⟩, (Function.iterate_succ_apply' T n x₀).symm⟩
  obtain ⟨xStar, _, φ, hφ_mono, hφ_lim⟩ := hcl_comp.tendsto_subseq hmem_cl
  let ψ : ℕ → ℕ := fun k ↦ φ k + 1
  have hψ_mono : StrictMono ψ := fun a b hab ↦ Nat.succ_lt_succ (hφ_mono hab)
  have hxStarS : xStar ∈ S := hclosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ huS (ψ k))
  have hmon_or_anti : Monotone u ∨ Antitone u := by
    rcases h₀ with hle | hge
    · exact Or.inl (monotone_iterate_of_le hmaps hmono hx₀ hle)
    · exact Or.inr (antitone_iterate_of_ge hmaps hmono hx₀ hge)
  have hfull_lim : Tendsto u atTop (nhds xStar) :=
    hcompat u xStar huS hmon_or_anti ⟨ψ, hψ_mono, hφ_lim⟩
  have hcomp_xStar : ∀ n, AreComparable (u n) xStar := by
    rcases h₀ with hle | hge
    · exact fun n ↦
        Or.inl (hreg.1 u xStar (monotone_iterate_of_le hmaps hmono hx₀ hle) hfull_lim n)
    · exact fun n ↦
        Or.inr (hreg.2 u xStar (antitone_iterate_of_ge hmaps hmono hx₀ hge) hfull_lim n)
  let O' : Set E := insert xStar (range u)
  have hO'_sub : O' ⊆ S := insert_subset hxStarS hO_sub
  have hO'_chain : IsChain (· ≤ ·) O' := by
    intro a ha b hb _
    simp only [O', mem_insert_iff, mem_range] at ha hb
    rcases ha with rfl | ⟨m, rfl⟩ <;> rcases hb with rfl | ⟨n, rfl⟩
    · exact Or.inl le_rfl
    · exact (hcomp_xStar n).symm
    · exact hcomp_xStar m
    · exact horb.2 m n
  have hcont_O' : ContinuousOn T O' := hccont O' hO'_sub hO'_chain
  have hT_lim : Tendsto (T ∘ u) atTop (nhds (T xStar)) :=
    (hcont_O' xStar (mem_insert _ _)).tendsto.comp
      (tendsto_nhdsWithin_iff.2
        ⟨hfull_lim, Eventually.of_forall fun n ↦ mem_insert_of_mem _ ⟨n, rfl⟩⟩)
  have hT_lim' : Tendsto (T ∘ u) atTop (nhds xStar) := by
    have : T ∘ u = fun n ↦ u (n + 1) := funext fun n ↦ (Function.iterate_succ_apply' T n x₀).symm
    rw [this]
    exact hfull_lim.comp (tendsto_add_atTop_nat 1)
  exact ⟨xStar, hxStarS, tendsto_nhds_unique hT_lim hT_lim'⟩

/-- Variant of Theorem 2.2 for a space `E` with `OrderClosedTopology`:
order regularity and compact-chain order-norm compatibility follow automatically from
`OrderClosedTopology`, so neither `IsOrderRegular` nor `IsOrderNormCompatibleOn` is required. -/
theorem exists_fixedPoint_of_isPartiallyCompact_of_orderClosed [OrderClosedTopology E]
    {T : E → E} {S : Set E}
    (hclosed : IsClosed S) (hmaps : MapsTo T S S)
    (hmono : MonotoneOn T S) (hcomp : IsPartiallyCompactOn T S)
    (hccont : IsChainContinuousOn T S)
    {x₀ : E} (hx₀ : x₀ ∈ S) (h₀ : x₀ ≤ T x₀ ∨ T x₀ ≤ x₀) :
    ∃ xStar ∈ S, T xStar = xStar := by
  let u : ℕ → E := fun n ↦ (T^[n]) x₀
  let v : ℕ → E := fun n ↦ u (n + 1)
  have huS : ∀ n, u n ∈ S := iterate_mem_of_mapsTo hmaps hx₀
  have horb := isChain_orbit_of_comparable hmaps hmono hx₀ h₀
  have hO_sub : range u ⊆ S := range_subset_iff.2 huS
  have hcl_comp : IsCompact (closure (T '' range u)) := hcomp (range u) hO_sub horb.1
  have hmem_cl : ∀ n, v n ∈ closure (T '' range u) := fun n ↦
    subset_closure ⟨u n, ⟨n, rfl⟩, (Function.iterate_succ_apply' T n x₀).symm⟩
  obtain ⟨xStar, _, φ, hφ_mono, hφ_lim⟩ := hcl_comp.tendsto_subseq hmem_cl
  have hv_lim : Tendsto v atTop (nhds xStar) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hN⟩ := hnot
    obtain ⟨θ, hθ_mono, hθ_ge⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.2 hN)
    obtain ⟨yStar, _, η, hη_mono, hη_lim⟩ := hcl_comp.tendsto_subseq (fun k ↦ hmem_cl (θ k))
    have hdist_ge : ε ≤ dist yStar xStar :=
      ge_of_tendsto (hη_lim.dist tendsto_const_nhds) (Eventually.of_forall fun k ↦ hθ_ge (η k))
    have hne : yStar ≠ xStar := dist_pos.1 (hε.trans_le hdist_ge)
    have hθη_mono : StrictMono (θ ∘ η) := hθ_mono.comp hη_mono
    have heq : yStar = xStar := by
      rcases h₀ with hle | hge
      · have hv_mono : Monotone v := fun a b hab ↦
          monotone_iterate_of_le hmaps hmono hx₀ hle (Nat.add_le_add_right hab 1)
        have hle_x : ∀ m, v m ≤ xStar := fun m ↦
          ge_of_tendsto hφ_lim
            (eventually_atTop.2 ⟨m, fun k hk ↦ hv_mono (hk.trans (hφ_mono.id_le k))⟩)
        have hle_y : ∀ m, v m ≤ yStar := fun m ↦
          ge_of_tendsto hη_lim
            (eventually_atTop.2 ⟨m, fun k hk ↦ hv_mono (hk.trans (hθη_mono.id_le k))⟩)
        exact le_antisymm
          (le_of_tendsto hη_lim (Eventually.of_forall fun k ↦ hle_x (θ (η k))))
          (le_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hle_y (φ k)))
      · have hv_anti : Antitone v := fun a b hab ↦
          antitone_iterate_of_ge hmaps hmono hx₀ hge (Nat.add_le_add_right hab 1)
        have hge_x : ∀ m, xStar ≤ v m := fun m ↦
          le_of_tendsto hφ_lim
            (eventually_atTop.2 ⟨m, fun k hk ↦ hv_anti (hk.trans (hφ_mono.id_le k))⟩)
        have hge_y : ∀ m, yStar ≤ v m := fun m ↦
          le_of_tendsto hη_lim
            (eventually_atTop.2 ⟨m, fun k hk ↦ hv_anti (hk.trans (hθη_mono.id_le k))⟩)
        exact le_antisymm
          (ge_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hge_y (φ k)))
          (ge_of_tendsto hη_lim (Eventually.of_forall fun k ↦ hge_x (θ (η k))))
    exact hne heq
  have hfull_lim : Tendsto u atTop (nhds xStar) := (tendsto_add_atTop_iff_nat 1).1 hv_lim
  have hxStarS : xStar ∈ S := hclosed.mem_of_tendsto hfull_lim (Eventually.of_forall huS)
  have hreg : IsOrderRegular E := OrderClosedTopology.isOrderRegular
  have hcomp_xStar : ∀ n, AreComparable (u n) xStar := by
    rcases h₀ with hle | hge
    · exact fun n ↦
        Or.inl (hreg.1 u xStar (monotone_iterate_of_le hmaps hmono hx₀ hle) hfull_lim n)
    · exact fun n ↦
        Or.inr (hreg.2 u xStar (antitone_iterate_of_ge hmaps hmono hx₀ hge) hfull_lim n)
  let O' : Set E := insert xStar (range u)
  have hO'_sub : O' ⊆ S := insert_subset hxStarS hO_sub
  have hO'_chain : IsChain (· ≤ ·) O' := by
    intro a ha b hb _
    simp only [O', mem_insert_iff, mem_range] at ha hb
    rcases ha with rfl | ⟨m, rfl⟩ <;> rcases hb with rfl | ⟨n, rfl⟩
    · exact Or.inl le_rfl
    · exact (hcomp_xStar n).symm
    · exact hcomp_xStar m
    · exact horb.2 m n
  have hcont_O' : ContinuousOn T O' := hccont O' hO'_sub hO'_chain
  have hT_lim : Tendsto (T ∘ u) atTop (nhds (T xStar)) :=
    (hcont_O' xStar (mem_insert _ _)).tendsto.comp
      (tendsto_nhdsWithin_iff.2
        ⟨hfull_lim, Eventually.of_forall fun n ↦ mem_insert_of_mem _ ⟨n, rfl⟩⟩)
  have hT_lim' : Tendsto (T ∘ u) atTop (nhds xStar) := by
    have : T ∘ u = v := funext fun n ↦ (Function.iterate_succ_apply' T n x₀).symm
    rw [this]
    exact hv_lim
  exact ⟨xStar, hxStarS, tendsto_nhds_unique hT_lim hT_lim'⟩

end SharedHelpers

/-- A closed subset `S` of a complete normed space mapped into itself by `T` is `T`-orbitally
complete. -/
theorem isOrbitallyCompleteOn_of_mapsTo_isClosed {E : Type*} [SeminormedAddCommGroup E]
    [CompleteSpace E] {T : E → E} {S : Set E}
    (hclosed : IsClosed S) (hmaps : MapsTo T S S) : IsOrbitallyCompleteOn T S := by
  intro x₀ hx₀ u huOrb hcauchy
  obtain ⟨xStar, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have huS : ∀ n, u n ∈ S := by
    intro n
    obtain ⟨k, hk⟩ := huOrb n
    rw [← hk]
    exact iterate_mem_of_mapsTo hmaps hx₀ k
  exact ⟨xStar, hclosed.mem_of_tendsto hlim (Eventually.of_forall huS), hlim⟩

section SolutionMapHelpers

variable {E : Type*} [NormedRing E] [PartialOrder E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma solution_map_norm_bound {A B C : E → E} {S : Set E} {T : E → E}
    {ψ_A ψ_C : ℝ → ℝ} (hA_lip : IsPartiallyDLipschitzOn ψ_A A S)
    (hC_lip : IsPartiallyDLipschitzOn ψ_C C S)
    (hB_bdd : IsBounded (B '' S)) (hT_maps : MapsTo T S S)
    (hT_eq : ∀ y ∈ S, A (T y) * B y + C (T y) = T y)
    {y₁ y₂ : E} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hcomp_T : AreComparable (T y₁) (T y₂)) :
    ‖T y₁ - T y₂‖ ≤
      (setNorm (B '' S) * ψ_A ‖T y₁ - T y₂‖ + ψ_C ‖T y₁ - T y₂‖) +
        ‖A (T y₂)‖ * ‖B y₁ - B y₂‖ := by
  have hsplit : T y₁ - T y₂ =
      (A (T y₁) * B y₁ - A (T y₂) * B y₁) + A (T y₂) * (B y₁ - B y₂) +
        (C (T y₁) - C (T y₂)) := by
    conv_lhs => rw [← hT_eq y₁ hy₁, ← hT_eq y₂ hy₂]
    rw [mul_sub]
    abel
  have hBy₁_le : ‖B y₁‖ ≤ setNorm (B '' S) := norm_le_setNorm hB_bdd ⟨y₁, hy₁, rfl⟩
  have hA_diff : ‖A (T y₁) - A (T y₂)‖ ≤ ψ_A ‖T y₁ - T y₂‖ :=
    hA_lip.2 (T y₁) (hT_maps hy₁) (T y₂) (hT_maps hy₂) hcomp_T
  have hC_diff : ‖C (T y₁) - C (T y₂)‖ ≤ ψ_C ‖T y₁ - T y₂‖ :=
    hC_lip.2 (T y₁) (hT_maps hy₁) (T y₂) (hT_maps hy₂) hcomp_T
  calc
    ‖T y₁ - T y₂‖
        = ‖(A (T y₁) * B y₁ - A (T y₂) * B y₁) + A (T y₂) * (B y₁ - B y₂) +
            (C (T y₁) - C (T y₂))‖ := by rw [hsplit]
    _ ≤ ‖(A (T y₁) * B y₁ - A (T y₂) * B y₁) + A (T y₂) * (B y₁ - B y₂)‖ +
          ‖C (T y₁) - C (T y₂)‖ := norm_add_le _ _
    _ ≤ ‖A (T y₁) * B y₁ - A (T y₂) * B y₁‖ + ‖A (T y₂) * (B y₁ - B y₂)‖ +
          ‖C (T y₁) - C (T y₂)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ‖A (T y₁) - A (T y₂)‖ * ‖B y₁‖ + ‖A (T y₂)‖ * ‖B y₁ - B y₂‖ +
          ‖C (T y₁) - C (T y₂)‖ := by
        rw [← sub_mul]
        exact add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) le_rfl
    _ ≤ ψ_A ‖T y₁ - T y₂‖ * setNorm (B '' S) + ‖A (T y₂)‖ * ‖B y₁ - B y₂‖ +
          ψ_C ‖T y₁ - T y₂‖ :=
        add_le_add
          (add_le_add
            (mul_le_mul hA_diff hBy₁_le (norm_nonneg _) (hA_lip.1.nonneg (norm_nonneg _)))
            le_rfl)
          hC_diff
    _ = (setNorm (B '' S) * ψ_A ‖T y₁ - T y₂‖ + ψ_C ‖T y₁ - T y₂‖) +
          ‖A (T y₂)‖ * ‖B y₁ - B y₂‖ := by ring

private lemma chain_properties_of_solution_map {A B C : E → E} {S : Set E} {T : E → E}
    {ψ_A ψ_C : ℝ → ℝ} (hpbddS : IsPartiallyBoundedSet S)
    (hA_lip : IsPartiallyDLipschitzOn ψ_A A S) (hC_lip : IsPartiallyDLipschitzOn ψ_C C S)
    (hB_pcc : IsPartiallyCompletelyContinuousOn B S) (hB_bdd : IsBounded (B '' S))
    (hT_maps : MapsTo T S S) (hT_mono : MonotoneOn T S)
    (hT_eq : ∀ y ∈ S, A (T y) * B y + C (T y) = T y)
    (hcontr : ∀ r > 0, setNorm (B '' S) * ψ_A r + ψ_C r < r) :
    IsChainContinuousOn T S ∧ IsPartiallyCompactOn T S := by
  let ψ : ℝ → ℝ := fun r ↦ setNorm (B '' S) * ψ_A r + ψ_C r
  have hψ : IsDFunction ψ := (hA_lip.1.const_mul (setNorm_nonneg _)).add hC_lip.1
  have hchain_bound : ∀ {C₀ : Set E}, C₀ ⊆ S → IsChain (· ≤ ·) C₀ →
      IsBounded (T '' C₀) ∧ ∀ x ∈ C₀, ∀ y ∈ C₀, ‖T x - T y‖ ≤ Metric.diam (T '' C₀) := by
    intro C₀ hC₀S hC₀
    have hTC₀_sub : T '' C₀ ⊆ S := image_subset_iff.2 fun y hy ↦ hT_maps (hC₀S hy)
    have hTC₀_chain : IsChain (· ≤ ·) (T '' C₀) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _
      rcases isChain_areComparable hC₀ hx hy with hle | hge
      · exact Or.inl (hT_mono (hC₀S hx) (hC₀S hy) hle)
      · exact Or.inr (hT_mono (hC₀S hy) (hC₀S hx) hge)
    have hTC₀_bdd : IsBounded (T '' C₀) := hpbddS (T '' C₀) hTC₀_sub hTC₀_chain
    refine ⟨hTC₀_bdd, fun x hx y hy ↦ ?_⟩
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hTC₀_bdd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  refine ⟨?_, ?_⟩
  · intro C₀ hC₀S hC₀ a ha
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨_, hdiam⟩ := hchain_bound hC₀S hC₀
    let R := Metric.diam (T '' C₀) + 1
    have hR_pos : 0 < R := by linarith [Metric.diam_nonneg (s := T '' C₀)]
    let ε' := min ε R
    have hε' : 0 < ε' := lt_min hε hR_pos
    obtain ⟨δ₀, hδ₀, hgap⟩ := hψ.exists_pos_le_sub_of_lt hcontr (half_pos hε')
      ((half_le_self hε'.le).trans (min_le_right ε R))
    let c := ‖A (T a)‖ + 1
    have hc : 0 < c := by positivity
    have hB_cont_a := hB_pcc.1.continuousOn_of_isChain hC₀S hC₀ a ha
    rw [Metric.continuousWithinAt_iff] at hB_cont_a
    obtain ⟨δ, hδ, hB_ball⟩ := hB_cont_a (δ₀ / (2 * c)) (div_pos hδ₀ (by positivity))
    refine ⟨δ, hδ, fun x hx hxa ↦ ?_⟩
    rw [dist_eq_norm] at hxa ⊢
    by_contra! hge
    have hlo : ε' / 2 ≤ ‖T x - T a‖ := (half_le_self hε'.le).trans ((min_le_left ε R).trans hge)
    have hhi : ‖T x - T a‖ ≤ R := (hdiam x hx a ha).trans (by linarith)
    have hcomp_T : AreComparable (T x) (T a) := by
      rcases isChain_areComparable hC₀ hx ha with hle | hge'
      · exact Or.inl (hT_mono (hC₀S hx) (hC₀S ha) hle)
      · exact Or.inr (hT_mono (hC₀S ha) (hC₀S hx) hge')
    have hnorm := solution_map_norm_bound hA_lip hC_lip hB_bdd hT_maps hT_eq
      (hC₀S hx) (hC₀S ha) hcomp_T
    have hB_lt : ‖B x - B a‖ < δ₀ / (2 * c) := by
      simpa only [dist_eq_norm] using hB_ball hx (by simpa only [dist_eq_norm] using hxa)
    have hmul_lt : ‖A (T a)‖ * ‖B x - B a‖ < δ₀ / 2 := by
      calc
        ‖A (T a)‖ * ‖B x - B a‖ ≤ c * ‖B x - B a‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < c * (δ₀ / (2 * c)) := mul_lt_mul_of_pos_left hB_lt hc
        _ = δ₀ / 2 := by field_simp [hc.ne']
    have hgap_xa : δ₀ ≤ ‖T x - T a‖ - ψ ‖T x - T a‖ := hgap _ ⟨hlo, hhi⟩
    dsimp [ψ] at hgap_xa
    linarith
  · intro C₀ hC₀S hC₀
    rcases C₀.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · obtain ⟨_, hdiam⟩ := hchain_bound hC₀S hC₀
      have hC₀_bdd : IsBounded C₀ := hpbddS C₀ hC₀S hC₀
      have hBC₀_comp : IsCompact (closure (B '' C₀)) := hB_pcc.2 C₀ hC₀S hC₀ hC₀_bdd
      refine TotallyBounded.isCompact_of_isClosed ?_ isClosed_closure
      refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
      let R := Metric.diam (T '' C₀) + 1
      have hR_pos : 0 < R := by linarith [Metric.diam_nonneg (s := T '' C₀)]
      let ε' := min (ε / 2) R
      have hε' : 0 < ε' := lt_min (half_pos hε) hR_pos
      obtain ⟨δ₀, hδ₀, hgap⟩ := hψ.exists_pos_le_sub_of_lt hcontr (half_pos hε')
        ((half_le_self hε'.le).trans (min_le_right (ε / 2) R))
      let c := ‖A (T a)‖ + ψ_A R + 1
      have hc : 0 < c := by linarith [norm_nonneg (A (T a)), hA_lip.1.nonneg hR_pos.le]
      have hc_bound : ∀ y ∈ C₀, ‖A (T y)‖ ≤ c := by
        intro y hy
        have hcomp_ya : AreComparable (T y) (T a) := by
          rcases isChain_areComparable hC₀ hy ha with hle | hge
          · exact Or.inl (hT_mono (hC₀S hy) (hC₀S ha) hle)
          · exact Or.inr (hT_mono (hC₀S ha) (hC₀S hy) hge)
        have hya_le : ‖T y - T a‖ ≤ R := (hdiam y hy a ha).trans (by linarith)
        calc
          ‖A (T y)‖ ≤ ‖A (T a)‖ + ‖A (T y) - A (T a)‖ := norm_le_insert' _ _
          _ ≤ ‖A (T a)‖ + ψ_A ‖T y - T a‖ :=
            add_le_add le_rfl
              (hA_lip.2 (T y) (hT_maps (hC₀S hy)) (T a) (hT_maps (hC₀S ha)) hcomp_ya)
          _ ≤ ‖A (T a)‖ + ψ_A R :=
            add_le_add le_rfl (hA_lip.1.monotoneOn (norm_nonneg _) hR_pos.le hya_le)
          _ ≤ c := by linarith
      have hBC₀_tb : TotallyBounded (B '' C₀) := hBC₀_comp.totallyBounded.subset subset_closure
      obtain ⟨F₀, hF₀_fin, hF₀_cov⟩ :=
        Metric.totallyBounded_iff.1 hBC₀_tb (δ₀ / (4 * c)) (div_pos hδ₀ (by positivity))
      classical
      let F : Finset E :=
        hF₀_fin.toFinset.filter fun z ↦ (Metric.ball z (δ₀ / (4 * c)) ∩ (B '' C₀)).Nonempty
      have hex_y : ∀ z ∈ F, ∃ y ∈ C₀, B y ∈ Metric.ball z (δ₀ / (4 * c)) := by
        intro z hz
        obtain ⟨w, hwb, y, hyC₀, rfl⟩ := (Finset.mem_filter.1 hz).2
        exact ⟨y, hyC₀, hwb⟩
      choose g hgC₀ hgBall using hex_y
      let TFin : Finset E := F.attach.image fun p ↦ T (g p.1 p.2)
      refine ⟨(TFin : Set E), Finset.finite_toSet TFin, ?_⟩
      intro w hw
      obtain ⟨u, hu, hwu⟩ := mem_closure_iff.1 hw (ε / 2) (half_pos hε)
      obtain ⟨y, hyC₀, rfl⟩ := hu
      obtain ⟨z, hzF₀, hBz⟩ := mem_iUnion₂.1 (hF₀_cov ⟨y, hyC₀, rfl⟩)
      have hzF : z ∈ F :=
        Finset.mem_filter.2 ⟨hF₀_fin.mem_toFinset.2 hzF₀, ⟨B y, hBz, ⟨y, hyC₀, rfl⟩⟩⟩
      let yᵢ := g z hzF
      have hyᵢC₀ : yᵢ ∈ C₀ := hgC₀ z hzF
      have hTyᵢ_mem : T yᵢ ∈ (TFin : Set E) := by
        rw [Finset.mem_coe]
        exact Finset.mem_image.2 ⟨⟨z, hzF⟩, Finset.mem_attach _ _, rfl⟩
      refine mem_iUnion₂.2 ⟨T yᵢ, hTyᵢ_mem, ?_⟩
      rw [mem_ball, dist_eq_norm]
      have hBy_yᵢ : ‖B y - B yᵢ‖ < δ₀ / (2 * c) := by
        have h1 : ‖B y - z‖ < δ₀ / (4 * c) := by simpa only [mem_ball, dist_eq_norm] using hBz
        have h2 : ‖B yᵢ - z‖ < δ₀ / (4 * c) := by
          simpa only [mem_ball, dist_eq_norm] using hgBall z hzF
        calc
          ‖B y - B yᵢ‖ ≤ ‖B y - z‖ + ‖z - B yᵢ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖B y - z‖ + ‖B yᵢ - z‖ := by rw [norm_sub_rev z (B yᵢ)]
          _ < δ₀ / (4 * c) + δ₀ / (4 * c) := add_lt_add h1 h2
          _ = δ₀ / (2 * c) := by field_simp [hc.ne']; ring
      have hTy_yᵢ : ‖T y - T yᵢ‖ < ε / 2 := by
        by_contra! hge
        have hlo : ε' / 2 ≤ ‖T y - T yᵢ‖ :=
          (half_le_self hε'.le).trans ((min_le_left (ε / 2) R).trans hge)
        have hhi : ‖T y - T yᵢ‖ ≤ R := (hdiam y hyC₀ yᵢ hyᵢC₀).trans (by linarith)
        have hcomp_T : AreComparable (T y) (T yᵢ) := by
          rcases isChain_areComparable hC₀ hyC₀ hyᵢC₀ with hle | hge'
          · exact Or.inl (hT_mono (hC₀S hyC₀) (hC₀S hyᵢC₀) hle)
          · exact Or.inr (hT_mono (hC₀S hyᵢC₀) (hC₀S hyC₀) hge')
        have hnorm := solution_map_norm_bound hA_lip hC_lip hB_bdd hT_maps hT_eq
          (hC₀S hyC₀) (hC₀S hyᵢC₀) hcomp_T
        have hmul_lt : ‖A (T yᵢ)‖ * ‖B y - B yᵢ‖ < δ₀ / 2 := by
          calc
            ‖A (T yᵢ)‖ * ‖B y - B yᵢ‖ ≤ c * ‖B y - B yᵢ‖ :=
              mul_le_mul_of_nonneg_right (hc_bound yᵢ hyᵢC₀) (norm_nonneg _)
            _ < c * (δ₀ / (2 * c)) := mul_lt_mul_of_pos_left hBy_yᵢ hc
            _ = δ₀ / 2 := by field_simp [hc.ne']
        have hgap_yyᵢ : δ₀ ≤ ‖T y - T yᵢ‖ - ψ ‖T y - T yᵢ‖ := hgap _ ⟨hlo, hhi⟩
        dsimp [ψ] at hgap_yyᵢ
        linarith
      rw [dist_eq_norm] at hwu
      calc
        ‖w - T yᵢ‖ ≤ ‖w - T y‖ + ‖T y - T yᵢ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hwu hTy_yᵢ
        _ = ε := add_halves ε

end SolutionMapHelpers

section SectionThreeTheorems

variable {E : Type*} [NormedRing E] [CompleteSpace E]
  [PartialOrder E] [IsOrderedAddMonoid E] [MulPosMono E]

/-- Theorem 3.1 of `arXiv:2301.03336v1`:
let `S` be a nonempty closed and partially bounded subset of an order-regular partially ordered
Banach algebra `(E, ≤, ‖·‖)` such that `≤` and `‖·‖` are compatible on `S`. Let
`A : E → E⁺`, `B : S → E⁺`, and `C : E → E` be nondecreasing operators such that:
1. `A` and `C` are partially nonlinear $\mathcal{D}$-Lipschitzian on `E` with
   $\mathcal{D}$-functions `ψ_A` and `ψ_C`;
2. `B` is continuous, bounded, and partially compact on `S`;
3. there exists `x₀ ∈ S` such that `x₀ ≤ A x₀ * B y + C x₀` for all `y ∈ S` (or
   `A x₀ * B y + C x₀ ≤ x₀` for all `y ∈ S`);
4. `A x * B y + C x ∈ S` for all `x, y ∈ S`;
5. every pair of elements in `E` has a common upper or lower bound in `E`.
If `‖B(S)‖ * ψ_A r + ψ_C r < r` for all `r > 0`, then `x = A x * B x + C x` admits a solution
`x^* ∈ S`. -/
theorem exists_fixedPoint_mul_add_of_partiallyCompact [PosMulMono E] {A B C : E → E} {S : Set E}
    {ψ_A ψ_C : ℝ → ℝ}
    (hclosed : IsClosed S) (hpbddS : IsPartiallyBoundedSet S)
    (hreg : IsOrderRegular E) (hcompat : IsOrderNormCompatibleOn S)
    (hA_pos : IsPositiveOperatorOn A univ) (hB_pos : IsPositiveOperatorOn B S)
    (hA_mono : Monotone A) (hB_mono : MonotoneOn B S) (hC_mono : Monotone C)
    (hA_lip : IsPartiallyDLipschitzOn ψ_A A univ) (hC_lip : IsPartiallyDLipschitzOn ψ_C C univ)
    (hB_cont : ContinuousOn B S) (hB_pcomp : IsPartiallyCompactOn B S)
    (hB_bdd : IsBounded (B '' S))
    (hx₀ : ∃ x₀ ∈ S, (∀ y ∈ S, x₀ ≤ A x₀ * B y + C x₀) ∨ (∀ y ∈ S, A x₀ * B y + C x₀ ≤ x₀))
    (hinv : ∀ x ∈ S, ∀ y ∈ S, A x * B y + C x ∈ S)
    (hbound : ∀ x y : E, (∃ u : E, x ≤ u ∧ y ≤ u) ∨ (∃ l : E, l ≤ x ∧ l ≤ y))
    (hcontr : ∀ r > 0, setNorm (B '' S) * ψ_A r + ψ_C r < r) :
    ∃ xStar ∈ S, xStar = A xStar * B xStar + C xStar := by
  let M := setNorm (B '' S)
  let ψ : ℝ → ℝ := fun r ↦ M * ψ_A r + ψ_C r
  have hψ : IsDFunction ψ := (hA_lip.1.const_mul (setNorm_nonneg _)).add hC_lip.1
  let Ay : E → E → E := fun y x ↦ A x * B y + C x
  have hAy_mono : ∀ y ∈ S, Monotone (Ay y) := by
    intro y hy x₁ x₂ hle
    exact add_le_add (mul_le_mul_of_nonneg_right (hA_mono hle) (hB_pos hy)) (hC_mono hle)
  have hAy_con : ∀ y ∈ S, IsPartiallyDContractionOn ψ (Ay y) univ := by
    intro y hy
    refine ⟨⟨hψ, fun x₁ _ x₂ _ hcomp ↦ ?_⟩, hcontr⟩
    have hsplit : Ay y x₁ - Ay y x₂ = (A x₁ - A x₂) * B y + (C x₁ - C x₂) := by
      dsimp [Ay]; rw [sub_mul]; abel
    calc
      ‖Ay y x₁ - Ay y x₂‖ ≤ ‖(A x₁ - A x₂) * B y‖ + ‖C x₁ - C x₂‖ := by
        rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖A x₁ - A x₂‖ * ‖B y‖ + ‖C x₁ - C x₂‖ := add_le_add (norm_mul_le _ _) le_rfl
      _ ≤ ψ_A ‖x₁ - x₂‖ * M + ψ_C ‖x₁ - x₂‖ :=
        add_le_add
          (mul_le_mul (hA_lip.2 x₁ (mem_univ _) x₂ (mem_univ _) hcomp)
            (norm_le_setNorm hB_bdd ⟨y, hy, rfl⟩) (norm_nonneg _) (hA_lip.1.nonneg (norm_nonneg _)))
          (hC_lip.2 x₁ (mem_univ _) x₂ (mem_univ _) hcomp)
      _ = ψ ‖x₁ - x₂‖ := by dsimp [ψ]; ring
  obtain ⟨x₀, hx₀S, hx₀_ineq⟩ := hx₀
  have hAy_mapsS : ∀ y ∈ S, MapsTo (Ay y) S S := fun y hy x hx ↦ hinv x hx y hy
  have hAy_unique : ∀ y ∈ S, ∃! xStar, xStar ∈ (univ : Set E) ∧ Ay y xStar = xStar := by
    intro y hy
    refine existsUnique_fixedPoint_of_isPartiallyDContraction (mapsTo_univ _ _)
      (fun a _ b _ h ↦ hAy_mono y hy h)
      (isOrbitallyCompleteOn_of_mapsTo_isClosed (isClosed_univ (X := E)) (mapsTo_univ _ _))
      (hAy_con y hy) (Or.inr hreg)
      (fun a _ b _ ↦ by
        rcases hbound a b with ⟨u, hau, hbu⟩ | ⟨l, hla, hlb⟩
        · exact Or.inl ⟨u, mem_univ _, hau, hbu⟩
        · exact Or.inr ⟨l, mem_univ _, hla, hlb⟩)
      (mem_univ x₀) ?_
    rcases hx₀_ineq with hle | hge
    · exact Or.inl (hle y hy)
    · exact Or.inr (hge y hy)
  classical
  let T : E → E := fun y ↦ if hy : y ∈ S then (hAy_unique y hy).choose else x₀
  have hT_fix : ∀ y ∈ S, Ay y (T y) = T y := by
    intro y hy
    dsimp [T]
    rw [dite_eq_left hy]
    exact (hAy_unique y hy).choose_spec.1.2
  have hT_eq_unique : ∀ y ∈ S, ∀ x : E, Ay y x = x → x = T y := by
    intro y hy x hx
    dsimp [T]
    rw [dite_eq_left hy]
    exact (hAy_unique y hy).choose_spec.2 x ⟨mem_univ _, hx⟩
  have hT_maps : MapsTo T S S := by
    intro y hy
    have h0 : x₀ ≤ Ay y x₀ ∨ Ay y x₀ ≤ x₀ := by
      rcases hx₀_ineq with hle | hge
      · exact Or.inl (hle y hy)
      · exact Or.inr (hge y hy)
    obtain ⟨xS, hxSS, hxSFix⟩ := exists_fixedPoint_of_isPartiallyDContraction (hAy_mapsS y hy)
      (fun a _ b _ h ↦ hAy_mono y hy h)
      (isOrbitallyCompleteOn_of_mapsTo_isClosed hclosed (hAy_mapsS y hy))
      ⟨⟨hψ, fun a _ b _ hc ↦ (hAy_con y hy).1.2 a (mem_univ _) b (mem_univ _) hc⟩, hcontr⟩
      (Or.inr hreg) hx₀S h0
    have heq : xS = T y := hT_eq_unique y hy xS hxSFix
    rwa [← heq]
  have hT_mono : MonotoneOn T S := by
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    have hsub : T y₁ ≤ Ay y₂ (T y₁) := by
      calc
        T y₁ = Ay y₁ (T y₁) := (hT_fix y₁ hy₁).symm
        _ = A (T y₁) * B y₁ + C (T y₁) := rfl
        _ ≤ A (T y₁) * B y₂ + C (T y₁) :=
          add_le_add_left (mul_le_mul_of_nonneg_left (hB_mono hy₁ hy₂ hy₁₂) (hA_pos (mem_univ _))) _
    obtain ⟨w, _, hwFix, hTy₁_le_w⟩ := exists_fixedPoint_ge_of_isPartiallyDContraction
      (hAy_mapsS y₂ hy₂) (fun a _ b _ h ↦ hAy_mono y₂ hy₂ h)
      (isOrbitallyCompleteOn_of_mapsTo_isClosed hclosed (hAy_mapsS y₂ hy₂))
      ⟨⟨hψ, fun a _ b _ hc ↦ (hAy_con y₂ hy₂).1.2 a (mem_univ _) b (mem_univ _) hc⟩, hcontr⟩
      hreg (hT_maps hy₁) hsub
    rwa [hT_eq_unique y₂ hy₂ w hwFix] at hTy₁_le_w
  have hT_x₀_comp : x₀ ≤ T x₀ ∨ T x₀ ≤ x₀ := by
    rcases hx₀_ineq with hle | hge
    · obtain ⟨w, _, hwFix, hx₀_le_w⟩ := exists_fixedPoint_ge_of_isPartiallyDContraction
        (hAy_mapsS x₀ hx₀S) (fun a _ b _ h ↦ hAy_mono x₀ hx₀S h)
        (isOrbitallyCompleteOn_of_mapsTo_isClosed hclosed (hAy_mapsS x₀ hx₀S))
        ⟨⟨hψ, fun a _ b _ hc ↦ (hAy_con x₀ hx₀S).1.2 a (mem_univ _) b (mem_univ _) hc⟩, hcontr⟩
        hreg hx₀S (hle x₀ hx₀S)
      rw [hT_eq_unique x₀ hx₀S w hwFix] at hx₀_le_w
      exact Or.inl hx₀_le_w
    · obtain ⟨w, _, hwFix, hw_le_x₀⟩ := exists_fixedPoint_le_of_isPartiallyDContraction
        (hAy_mapsS x₀ hx₀S) (fun a _ b _ h ↦ hAy_mono x₀ hx₀S h)
        (isOrbitallyCompleteOn_of_mapsTo_isClosed hclosed (hAy_mapsS x₀ hx₀S))
        ⟨⟨hψ, fun a _ b _ hc ↦ (hAy_con x₀ hx₀S).1.2 a (mem_univ _) b (mem_univ _) hc⟩, hcontr⟩
        hreg hx₀S (hge x₀ hx₀S)
      rw [hT_eq_unique x₀ hx₀S w hwFix] at hw_le_x₀
      exact Or.inr hw_le_x₀
  have hA_lipS : IsPartiallyDLipschitzOn ψ_A A S :=
    ⟨hA_lip.1, fun x _ y _ hc ↦ hA_lip.2 x (mem_univ _) y (mem_univ _) hc⟩
  have hC_lipS : IsPartiallyDLipschitzOn ψ_C C S :=
    ⟨hC_lip.1, fun x _ y _ hc ↦ hC_lip.2 x (mem_univ _) y (mem_univ _) hc⟩
  have hB_pcc : IsPartiallyCompletelyContinuousOn B S :=
    ⟨isPartiallyContinuousOn_of_continuousOn hB_cont, hB_pcomp.isPartiallyTotallyBoundedOn⟩
  obtain ⟨hT_ccont, hT_pcomp⟩ := chain_properties_of_solution_map hpbddS hA_lipS hC_lipS
    hB_pcc hB_bdd hT_maps hT_mono hT_fix hcontr
  obtain ⟨xStar, hxStarS, hxStarFix⟩ := exists_fixedPoint_of_isPartiallyCompact_of_isOrderRegular
    hclosed hreg hT_maps hT_mono hT_pcomp hT_ccont hcompat hx₀S hT_x₀_comp
  refine ⟨xStar, hxStarS, ?_⟩
  have hfix := hT_fix xStar hxStarS
  rw [hxStarFix] at hfix
  exact hfix.symm

private lemma exists_fixedPoint_mul_add_of_inverse_aux
    {A B C invOp : E → E} {S : Set E} {ψ_A ψ_C : ℝ → ℝ}
    (hclosed : IsClosed S) (hpbddS : IsPartiallyBoundedSet S)
    (hreg : IsOrderRegular E)
    (hfp : ∀ {T : E → E}, MapsTo T S S → MonotoneOn T S → IsPartiallyCompactOn T S →
      IsChainContinuousOn T S → (∃ x₀ ∈ S, x₀ ≤ T x₀ ∨ T x₀ ≤ x₀) →
      ∃ xStar ∈ S, T xStar = xStar)
    (hB_pos : IsPositiveOperatorOn B S)
    (hA_mono : MonotoneOn A S) (hB_mono : MonotoneOn B S) (hC_mono : MonotoneOn C S)
    (hA_lip : IsPartiallyDLipschitzOn ψ_A A S) (hC_lip : IsPartiallyDLipschitzOn ψ_C C S)
    (hB_pcc : IsPartiallyCompletelyContinuousOn B S) (hB_bdd : IsBounded (B '' S))
    (hinv_maps : MapsTo invOp (B '' S) S) (hinv_mono : MonotoneOn invOp (B '' S))
    (hinv_sol : ∀ z ∈ B '' S, A (invOp z) * z + C (invOp z) = invOp z)
    (hinv_uniq : ∀ z ∈ B '' S, ∀ x ∈ S, A x * z + C x = x → x = invOp z)
    (hx₀ : ∃ x₀ ∈ S, x₀ ≤ A x₀ * B x₀ + C x₀ ∨ A x₀ * B x₀ + C x₀ ≤ x₀)
    (hclosed_op : ∀ x ∈ S, ∀ y ∈ S, A x * B y + C x ∈ S)
    (hcontr : ∀ r > 0, setNorm (B '' S) * ψ_A r + ψ_C r < r) :
    ∃ xStar ∈ S, xStar = A xStar * B xStar + C xStar := by
  let M := setNorm (B '' S)
  let ψ : ℝ → ℝ := fun r ↦ M * ψ_A r + ψ_C r
  have hψ : IsDFunction ψ := (hA_lip.1.const_mul (setNorm_nonneg _)).add hC_lip.1
  let T : E → E := invOp ∘ B
  have hT_maps : MapsTo T S S := fun y hy ↦ hinv_maps ⟨y, hy, rfl⟩
  have hT_mono : MonotoneOn T S := fun y₁ hy₁ y₂ hy₂ hy₁₂ ↦
    hinv_mono ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩ (hB_mono hy₁ hy₂ hy₁₂)
  have hT_eq : ∀ y ∈ S, A (T y) * B y + C (T y) = T y := fun y hy ↦ hinv_sol (B y) ⟨y, hy, rfl⟩
  obtain ⟨x₀, hx₀S, hx₀_ineq⟩ := hx₀
  let Ax₀ : E → E := fun x ↦ A x * B x₀ + C x
  have hAx₀_maps : MapsTo Ax₀ S S := fun x hx ↦ hclosed_op x hx x₀ hx₀S
  have hAx₀_mono : MonotoneOn Ax₀ S := fun x₁ hx₁ x₂ hx₂ hx₁₂ ↦
    add_le_add (mul_le_mul_of_nonneg_right (hA_mono hx₁ hx₂ hx₁₂) (hB_pos hx₀S))
      (hC_mono hx₁ hx₂ hx₁₂)
  have hAx₀_con : IsPartiallyDContractionOn ψ Ax₀ S := by
    refine ⟨⟨hψ, fun x₁ hx₁ x₂ hx₂ hcomp ↦ ?_⟩, hcontr⟩
    have hsplit : Ax₀ x₁ - Ax₀ x₂ = (A x₁ - A x₂) * B x₀ + (C x₁ - C x₂) := by
      dsimp [Ax₀]; rw [sub_mul]; abel
    calc
      ‖Ax₀ x₁ - Ax₀ x₂‖ ≤ ‖(A x₁ - A x₂) * B x₀‖ + ‖C x₁ - C x₂‖ := by
        rw [hsplit]; exact norm_add_le _ _
      _ ≤ ‖A x₁ - A x₂‖ * ‖B x₀‖ + ‖C x₁ - C x₂‖ := add_le_add (norm_mul_le _ _) le_rfl
      _ ≤ ψ_A ‖x₁ - x₂‖ * M + ψ_C ‖x₁ - x₂‖ :=
        add_le_add
          (mul_le_mul (hA_lip.2 x₁ hx₁ x₂ hx₂ hcomp)
            (norm_le_setNorm hB_bdd ⟨x₀, hx₀S, rfl⟩) (norm_nonneg _)
            (hA_lip.1.nonneg (norm_nonneg _)))
          (hC_lip.2 x₁ hx₁ x₂ hx₂ hcomp)
      _ = ψ ‖x₁ - x₂‖ := by dsimp [ψ]; ring
  have hT_x₀_comp : x₀ ≤ T x₀ ∨ T x₀ ≤ x₀ := by
    rcases hx₀_ineq with hle | hge
    · obtain ⟨w, hwS, hwFix, hx₀_le_w⟩ := exists_fixedPoint_ge_of_isPartiallyDContraction
        hAx₀_maps hAx₀_mono (isOrbitallyCompleteOn_of_mapsTo_isClosed hclosed hAx₀_maps)
        hAx₀_con hreg hx₀S hle
      have hw_eq : w = T x₀ := hinv_uniq (B x₀) ⟨x₀, hx₀S, rfl⟩ w hwS hwFix
      rw [hw_eq] at hx₀_le_w
      exact Or.inl hx₀_le_w
    · obtain ⟨w, hwS, hwFix, hw_le_x₀⟩ := exists_fixedPoint_le_of_isPartiallyDContraction
        hAx₀_maps hAx₀_mono (isOrbitallyCompleteOn_of_mapsTo_isClosed hclosed hAx₀_maps)
        hAx₀_con hreg hx₀S hge
      have hw_eq : w = T x₀ := hinv_uniq (B x₀) ⟨x₀, hx₀S, rfl⟩ w hwS hwFix
      rw [hw_eq] at hw_le_x₀
      exact Or.inr hw_le_x₀
  obtain ⟨hT_ccont, hT_pcomp⟩ := chain_properties_of_solution_map hpbddS hA_lip hC_lip
    hB_pcc hB_bdd hT_maps hT_mono hT_eq hcontr
  obtain ⟨xStar, hxStarS, hxStarFix⟩ :=
    hfp hT_maps hT_mono hT_pcomp hT_ccont ⟨x₀, hx₀S, hT_x₀_comp⟩
  refine ⟨xStar, hxStarS, ?_⟩
  have hfix := hT_eq xStar hxStarS
  rw [hxStarFix] at hfix
  exact hfix.symm

/-- Theorem 3.2 of `arXiv:2301.03336v1`:
let `S` be a closed and partially bounded subset of an order-regular partially ordered Banach
algebra `(E, ≤, ‖·‖)` such that `≤` and `‖·‖` are compatible on `S` (`IsOrderNormCompatibleOn S`,
repairing `main.tex:488`'s compact-chain phrasing to match `main.tex:554`). Let `A : S → E`,
`B : S → E⁺`, and `C : S → E` be nondecreasing operators (noting positivity of `A` on `S` is not
needed once the quotient inverse is given) such that:
1. `A` and `C` are partially nonlinear $\mathcal{D}$-Lipschitzian on `S` with
   $\mathcal{D}$-functions `ψ_A` and `ψ_C`;
2. `B` is bounded and partially completely continuous on `S`;
3. the inverse operator `invOp = ((I - C) / A)⁻¹` exists on `B(S)` into `S` and is nondecreasing
   (for every `z ∈ B(S)`, `invOp z ∈ S` is the unique solution in `S` of `A x * z + C x = x`);
4. there exists `x₀ ∈ S` such that `x₀ ≤ A x₀ * B x₀ + C x₀` or `A x₀ * B x₀ + C x₀ ≤ x₀`;
5. `A x * B y + C x ∈ S` for all `x, y ∈ S`.
If `‖B(S)‖ * ψ_A r + ψ_C r < r` for all `r > 0`, then `x = A x * B x + C x` admits a solution
`x^* ∈ S`. -/
theorem exists_fixedPoint_mul_add_of_inverse
    {A B C invOp : E → E} {S : Set E} {ψ_A ψ_C : ℝ → ℝ}
    (hclosed : IsClosed S) (hpbddS : IsPartiallyBoundedSet S)
    (hreg : IsOrderRegular E) (hcompat : IsOrderNormCompatibleOn S)
    (hB_pos : IsPositiveOperatorOn B S)
    (hA_mono : MonotoneOn A S) (hB_mono : MonotoneOn B S) (hC_mono : MonotoneOn C S)
    (hA_lip : IsPartiallyDLipschitzOn ψ_A A S) (hC_lip : IsPartiallyDLipschitzOn ψ_C C S)
    (hB_pcc : IsPartiallyCompletelyContinuousOn B S) (hB_bdd : IsBounded (B '' S))
    (hinv_maps : MapsTo invOp (B '' S) S) (hinv_mono : MonotoneOn invOp (B '' S))
    (hinv_sol : ∀ z ∈ B '' S, A (invOp z) * z + C (invOp z) = invOp z)
    (hinv_uniq : ∀ z ∈ B '' S, ∀ x ∈ S, A x * z + C x = x → x = invOp z)
    (hx₀ : ∃ x₀ ∈ S, x₀ ≤ A x₀ * B x₀ + C x₀ ∨ A x₀ * B x₀ + C x₀ ≤ x₀)
    (hclosed_op : ∀ x ∈ S, ∀ y ∈ S, A x * B y + C x ∈ S)
    (hcontr : ∀ r > 0, setNorm (B '' S) * ψ_A r + ψ_C r < r) :
    ∃ xStar ∈ S, xStar = A xStar * B xStar + C xStar :=
  exists_fixedPoint_mul_add_of_inverse_aux hclosed hpbddS hreg
    (fun hmaps hmono hcomp hccont ⟨_, hx₀S, h₀⟩ ↦
      exists_fixedPoint_of_isPartiallyCompact_of_isOrderRegular
        hclosed hreg hmaps hmono hcomp hccont hcompat hx₀S h₀)
    hB_pos hA_mono hB_mono hC_mono hA_lip hC_lip hB_pcc hB_bdd
    hinv_maps hinv_mono hinv_sol hinv_uniq hx₀ hclosed_op hcontr

/-- `OrderClosedTopology` specialization of Theorem 3.2 of `arXiv:2301.03336v1`
(`exists_fixedPoint_mul_add_of_inverse`), deriving `IsOrderRegular E` and compact-chain
convergence automatically from `[OrderClosedTopology E]`. -/
theorem exists_fixedPoint_mul_add_of_inverse_of_orderClosed [OrderClosedTopology E]
    {A B C invOp : E → E} {S : Set E} {ψ_A ψ_C : ℝ → ℝ}
    (hclosed : IsClosed S) (hpbddS : IsPartiallyBoundedSet S)
    (hB_pos : IsPositiveOperatorOn B S)
    (hA_mono : MonotoneOn A S) (hB_mono : MonotoneOn B S) (hC_mono : MonotoneOn C S)
    (hA_lip : IsPartiallyDLipschitzOn ψ_A A S) (hC_lip : IsPartiallyDLipschitzOn ψ_C C S)
    (hB_pcc : IsPartiallyCompletelyContinuousOn B S) (hB_bdd : IsBounded (B '' S))
    (hinv_maps : MapsTo invOp (B '' S) S) (hinv_mono : MonotoneOn invOp (B '' S))
    (hinv_sol : ∀ z ∈ B '' S, A (invOp z) * z + C (invOp z) = invOp z)
    (hinv_uniq : ∀ z ∈ B '' S, ∀ x ∈ S, A x * z + C x = x → x = invOp z)
    (hx₀ : ∃ x₀ ∈ S, x₀ ≤ A x₀ * B x₀ + C x₀ ∨ A x₀ * B x₀ + C x₀ ≤ x₀)
    (hclosed_op : ∀ x ∈ S, ∀ y ∈ S, A x * B y + C x ∈ S)
    (hcontr : ∀ r > 0, setNorm (B '' S) * ψ_A r + ψ_C r < r) :
    ∃ xStar ∈ S, xStar = A xStar * B xStar + C xStar :=
  exists_fixedPoint_mul_add_of_inverse_aux hclosed hpbddS OrderClosedTopology.isOrderRegular
    (fun hmaps hmono hcomp hccont ⟨_, hx₀S, h₀⟩ ↦
      exists_fixedPoint_of_isPartiallyCompact_of_orderClosed
        hclosed hmaps hmono hcomp hccont hx₀S h₀)
    hB_pos hA_mono hB_mono hC_mono hA_lip hC_lip hB_pcc hB_bdd
    hinv_maps hinv_mono hinv_sol hinv_uniq hx₀ hclosed_op hcontr

end SectionThreeTheorems

end Papers.arxiv_2301_03336
