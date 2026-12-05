module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Adelhütte, Frauke Liers, "Gamma
   counterparts for robust nonlinear combinatorial and discrete optimization",
   arXiv:2304.01688 (v1), https://arxiv.org/abs/2304.01688v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01688.UncertainConstraints

import Mathlib.Tactic.FinCases

/-!
# Linear-Uncertainty Constraint Reformulation and `Fin 2` Non-Vacuity Witnesses

Linear-uncertainty Fenchel-dualized constraint reformulation and `Fin 2`, `Γ = 1` non-vacuity
witnesses for uncertain constraints (`arXiv:2304.01688v1`, `UncertainConstraints_OR.tex`,
lines 221--290):

- `Papers.arxiv_2304_01688.linearDualConstraintFeasible`,
  `Papers.arxiv_2304_01688.linearDualConstraintCounterpart`,
  `Papers.arxiv_2304_01688.fst_image_linearDualConstraintFeasible_eq`,
  `Papers.arxiv_2304_01688.gammaConstraintCounterpart_eq_linearDual`,
  `Papers.arxiv_2304_01688.sInf_gammaConstraintCounterpart_eq_sInf_linearDual`,
  `Papers.arxiv_2304_01688.fst_image_linearDualConstraintFeasible_eq_of_eqOn`,
  `Papers.arxiv_2304_01688.gammaConstraintCounterpart_eq_linearDual_of_eqOn`,
  `Papers.arxiv_2304_01688.sInf_gammaConstraintCounterpart_eq_sInf_linearDual_of_eqOn`.
- `Papers.arxiv_2304_01688.fin2_concave_constraint_witness`,
  `Papers.arxiv_2304_01688.fin2_linear_constraint_witness`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_01688

open PaperLib

open TauCeti (piDotPairing)
open VariationalAnalysis (concaveConjugate supportFun)

/-! ### Private helpers -/

section Helpers

private lemma iInf_fst_image_ereal {α σ : Type*} (f : α → ℝ) (S : Set (α × σ)) :
    (⨅ x ∈ Prod.fst '' S, (f x : EReal)) = ⨅ y ∈ S, (f y.1 : EReal) :=
  le_antisymm
    (le_iInf₂ fun y hy ↦ iInf₂_le y.1 ⟨y, hy, rfl⟩)
    (le_iInf₂ fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ iInf₂_le y hy)

private lemma sInf_image_eq_sInf_of_fst_image_eq {α σ : Type*} (f : α → ℝ)
    {S : Set (α × σ)} {T : Set α} (hproj : Prod.fst '' S = T)
    (hT : T.Nonempty) (hbdd : BddBelow (f '' T)) :
    sInf (f '' T) = sInf ((fun y : α × σ ↦ f y.1) '' S) := by
  obtain ⟨x₀, hx₀⟩ := hT
  obtain ⟨y₀, hy₀, _⟩ := hproj ▸ hx₀
  have hbddS : BddBelow ((fun y : α × σ ↦ f y.1) '' S) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hM ⟨y.1, hproj ▸ ⟨y, hy, rfl⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨f y₀.1, y₀, hy₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact csInf_le hbdd ⟨y.1, hproj ▸ ⟨y, hy, rfl⟩, rfl⟩
  · refine le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hproj ▸ hx
    exact csInf_le hbddS ⟨y, hy, rfl⟩

private lemma piDotPairing_flip_injective (κ : Type*) [Fintype κ] :
    Function.Injective (piDotPairing κ).flip := by
  classical
  intro v₁ v₂ hv
  ext j
  have h := congrArg (fun f ↦ f (Pi.single j (1 : ℝ))) hv
  simpa [LinearMap.flip_apply, TauCeti.piDotPairing_apply, Pi.single_apply] using h

private lemma concaveOn_piDotPairing {κ : Type*} [Fintype κ] (c : κ → ℝ) :
    ConcaveOn ℝ Set.univ (fun u ↦ piDotPairing κ u c) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [smul_eq_mul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  exact le_of_eq (by ring)

private lemma mem_intrinsicInterior_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E) : u ∈ intrinsicInterior ℝ (Set.univ : Set E) :=
  interior_subset_intrinsicInterior (by rw [interior_univ]; exact Set.mem_univ u)

private lemma supportFun_ne_bot_of_nonempty {μ : Type*} [Fintype μ] {Z : Set (μ → ℝ)}
    (hZ : Z.Nonempty) (w : μ → ℝ) :
    supportFun (piDotPairing μ) Z w ≠ ⊥ := by
  obtain ⟨ζ₀, hζ₀⟩ := hZ
  have hle : (piDotPairing μ ζ₀ w : EReal) ≤ supportFun (piDotPairing μ) Z w :=
    VariationalAnalysis.le_supportFun (piDotPairing μ) hζ₀ w
  exact (lt_of_lt_of_le (EReal.bot_lt_coe _) hle).ne'

private lemma pairing_add_sub_pairing (a : ℝ) (S : EReal) :
    (a : EReal) + S - (a : EReal) = S := by
  rw [sub_eq_add_neg, add_assoc, add_comm S, ← add_assoc, ← sub_eq_add_neg, ← EReal.coe_sub,
    sub_self, EReal.coe_zero, zero_add]

private lemma discreteBudgetMax_fin2_unit {a b : ℝ} (ha : 0 ≤ a) :
    Optimization.discreteBudgetMax 1 (![a, b] : Fin 2 → ℝ) = max a b := by
  refine le_antisymm (Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_) ?_
  · rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simpa using le_max_of_le_left ha
    · have hcard : S = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi₀, fun j hj ↦ Finset.card_le_one.mp hS j hj i₀ hi₀⟩
      subst hcard
      fin_cases i₀ <;> simp
  · refine max_le ?_ ?_
    · simpa using Optimization.sum_le_discreteBudgetMax (Γ := 1) (w := ![a, b]) (S := {0}) (by simp)
    · simpa using Optimization.sum_le_discreteBudgetMax (Γ := 1) (w := ![a, b]) (S := {1}) (by simp)

private lemma mem_intrinsicInterior_Icc_fin1 {l r : ℝ} {u₀ : Fin 1 → ℝ}
    (hl : l < u₀ 0) (hr : u₀ 0 < r) :
    u₀ ∈ intrinsicInterior ℝ (Set.Icc (fun _ : Fin 1 ↦ l) (fun _ : Fin 1 ↦ r)) := by
  refine interior_subset_intrinsicInterior ?_
  rw [mem_interior]
  let δ : ℝ := min (u₀ 0 - l) (r - u₀ 0)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)
  refine ⟨Metric.ball u₀ δ, fun z hz ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hb := abs_lt.mp
    ((Real.norm_eq_abs ((z - u₀) 0) ▸ norm_le_pi_norm (z - u₀) 0).trans_lt hz)
  simp only [Pi.sub_apply] at hb
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [Subsingleton.elim j 0]; change l ≤ z 0
    linarith [min_le_left (u₀ 0 - l) (r - u₀ 0)]
  · rw [Subsingleton.elim j 0]; change z 0 ≤ r
    linarith [min_le_right (u₀ 0 - l) (r - u₀ 0)]

private lemma concaveOn_neg_mul_sq_sub_add {S : Set (Fin 1 → ℝ)} (hS : Convex ℝ S)
    {k : ℝ} (hk : 0 ≤ k) (c d : ℝ) :
    ConcaveOn ℝ S (fun u : Fin 1 → ℝ ↦ -k * (u 0 - c) ^ 2 + d) := by
  refine ⟨hS, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hdiff : 0 ≤ k * (a * b * (u 0 - v 0) ^ 2) :=
    mul_nonneg hk (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  have hid : k * (a * u 0 + b * v 0 - c) ^ 2 =
      a * (k * (u 0 - c) ^ 2) + b * (k * (v 0 - c) ^ 2) - k * (a * b * (u 0 - v 0) ^ 2) := by
    have h1 : (a * u 0 + b * v 0 - (a + b) * c) ^ 2 =
        (a + b) * (a * (u 0 - c) ^ 2 + b * (v 0 - c) ^ 2) - a * b * (u 0 - v 0) ^ 2 := by ring
    rw [hab, one_mul] at h1
    rw [h1]
    ring
  have hd : a * d + b * d = d := by rw [← add_mul, hab, one_mul]
  linarith [hid, hdiff, hd]

private lemma gammaSubsetObj_sup_fin2_unit_eq {α : Type*} {β : Fin 2 → Type*}
    {g : ∀ i : Fin 2, α → β i → ℝ} {U : ∀ i : Fin 2, Set (β i)} {uBar : ∀ i : Fin 2, β i}
    (huBar : ∀ i : Fin 2, uBar i ∈ U i) {x : α} {d : Fin 2 → ℝ} (hd0 : 0 ≤ d 0)
    (hdev : ∀ i : Fin 2, gammaDeviation (g i) (U i) (uBar i) x = ((d i : ℝ) : EReal)) :
    (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦ S.card ≤ 1),
      gammaSubsetObj g U uBar S x) =
      (((∑ i : Fin 2, g i x (uBar i)) + max (d 0) (d 1) : ℝ) : EReal) := by
  have hfin : ∀ i : Fin 2, gammaDeviation (g i) (U i) (uBar i) x ≠ ⊤ := fun i ↦ by
    rw [hdev i]; exact EReal.coe_ne_top _
  rw [gammaSubsetObj_sup_eq_coe_discreteBudgetMax_of_ne_top huBar 1 hfin]
  have htoReal : (fun i : Fin 2 ↦ (gammaDeviation (g i) (U i) (uBar i) x).toReal) =
      ![d 0, d 1] := by
    ext i; fin_cases i <;> simp [hdev]
  rw [htoReal, discreteBudgetMax_fin2_unit hd0]

private lemma gammaConstraintFeasible_congr_of_eqOn {ι α : Type*} {β : ι → Type*} [Fintype ι]
    {X : Set α} {g₁ g₂ : ∀ i, α → β i → ℝ} {U : ∀ i, Set (β i)} {uBar : ∀ i, β i}
    (huBar : ∀ i, uBar i ∈ U i) (hg : ∀ x ∈ X, ∀ i, ∀ u ∈ U i, g₁ i x u = g₂ i x u) (Γ : ℕ) :
    gammaConstraintFeasible X g₁ U uBar Γ = gammaConstraintFeasible X g₂ U uBar Γ := by
  classical
  ext x
  simp only [mem_gammaConstraintFeasible_iff]
  refine and_congr_right fun hx ↦ ?_
  have hsub : ∀ S : Finset ι, gammaSubsetObj g₁ U uBar S x = gammaSubsetObj g₂ U uBar S x := by
    intro S
    rw [gammaSubsetObj_apply, gammaSubsetObj_apply]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [gammaTermSup_apply, gammaTermSup_apply]
      exact iSup_congr fun u ↦ iSup_congr fun hu ↦ congrArg Real.toEReal (hg x hx i u hu)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact congrArg Real.toEReal (hg x hx i (uBar i) (huBar i))
  have hsup : (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
      gammaSubsetObj g₁ U uBar S x) =
      ⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset ι ↦ S.card ≤ Γ),
        gammaSubsetObj g₂ U uBar S x :=
    iSup_congr fun S ↦ iSup_congr fun _ ↦ hsub S
  rw [hsup]

end Helpers

/-! ### Section 4: Linear-uncertainty Fenchel-dualized constraint reformulation
(`\label{Theo:FenchelConstraint}` part 2) -/

section LinearDual

variable {ι α : Type*} {β γ : ι → Type*} [Fintype ι] [∀ i, Fintype (β i)] [∀ i, Fintype (γ i)]

/-- Feasible set of the linear-uncertainty Fenchel-dualized constraint $\Gamma$-counterpart
`\eqref{Prob:FenchelGammaCounterpartLinearConst}`: triples `(x, p, θ)` with `x ∈ X`, `p ≥ 0`,
`θ ≥ 0`, $\sum_i ((\overline{u}^i)^\top l_i(x) + p_i) + \Gamma \theta \le 0$, and
`δ*((A i)ᵀ (l x i) | Z i) ≤ p i + θ` for all `i : ι`. -/
def linearDualConstraintFeasible (X : Set α) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) : Set (α × (ι → ℝ) × ℝ) :=
  {xpθ | xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
    (∑ i : ι, (piDotPairing (β i) (uBar i) (l xpθ.1 i) + xpθ.2.1 i)) + (Γ : ℝ) * xpθ.2.2 ≤ 0 ∧
    ∀ i, supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ l xpθ.1 i) ≤
      ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal)}

lemma linearDualConstraintFeasible_def (X : Set α) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ) :
    linearDualConstraintFeasible X l A Z uBar = fun (Γ : ℕ) ↦
      {xpθ | xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
        (∑ i : ι, (piDotPairing (β i) (uBar i) (l xpθ.1 i) + xpθ.2.1 i)) +
          (Γ : ℝ) * xpθ.2.2 ≤ 0 ∧
        ∀ i, supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ l xpθ.1 i) ≤
          ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal)} := rfl

@[grind =]
lemma linearDualConstraintFeasible_apply (X : Set α) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (Γ : ℕ) :
    linearDualConstraintFeasible X l A Z uBar Γ =
      {xpθ | xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
        (∑ i : ι, (piDotPairing (β i) (uBar i) (l xpθ.1 i) + xpθ.2.1 i)) +
          (Γ : ℝ) * xpθ.2.2 ≤ 0 ∧
        ∀ i, supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ l xpθ.1 i) ≤
          ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal)} := rfl

@[simp, grind =]
lemma mem_linearDualConstraintFeasible_iff {X : Set α} {l : α → ∀ i, β i → ℝ}
    {A : ∀ i, Matrix (β i) (γ i) ℝ} {Z : ∀ i, Set (γ i → ℝ)} {uBar : ∀ i, β i → ℝ}
    {Γ : ℕ} {xpθ : α × (ι → ℝ) × ℝ} :
    xpθ ∈ linearDualConstraintFeasible X l A Z uBar Γ ↔
      xpθ.1 ∈ X ∧ (∀ i, 0 ≤ xpθ.2.1 i) ∧ 0 ≤ xpθ.2.2 ∧
        (∑ i : ι, (piDotPairing (β i) (uBar i) (l xpθ.1 i) + xpθ.2.1 i)) +
          (Γ : ℝ) * xpθ.2.2 ≤ 0 ∧
        ∀ i, supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ l xpθ.1 i) ≤
          ((xpθ.2.1 i + xpθ.2.2 : ℝ) : EReal) := Iff.rfl

@[simp, grind =]
lemma linearDualConstraintFeasible_empty (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (Γ : ℕ) : linearDualConstraintFeasible (∅ : Set α) l A Z uBar Γ = ∅ := by
  ext xpθ; simp

/-- Linear-uncertainty Fenchel-dualized constraint $\Gamma$-counterpart optimal value
`\eqref{Prob:FenchelGammaCounterpartLinearConst}` in `EReal`. -/
noncomputable def linearDualConstraintCounterpart (X : Set α) (f : α → ℝ)
    (l : α → ∀ i, β i → ℝ) (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ))
    (uBar : ∀ i, β i → ℝ) (Γ : ℕ) : EReal :=
  ⨅ xpθ ∈ linearDualConstraintFeasible X l A Z uBar Γ, (f xpθ.1 : EReal)

lemma linearDualConstraintCounterpart_def (X : Set α) (f : α → ℝ) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ) :
    linearDualConstraintCounterpart X f l A Z uBar = fun (Γ : ℕ) ↦
      ⨅ xpθ ∈ linearDualConstraintFeasible X l A Z uBar Γ, (f xpθ.1 : EReal) := rfl

@[grind =]
lemma linearDualConstraintCounterpart_apply (X : Set α) (f : α → ℝ) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (Γ : ℕ) :
    linearDualConstraintCounterpart X f l A Z uBar Γ =
      ⨅ xpθ ∈ linearDualConstraintFeasible X l A Z uBar Γ, (f xpθ.1 : EReal) := rfl

@[simp, grind =]
lemma linearDualConstraintCounterpart_empty (f : α → ℝ) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (Γ : ℕ) : linearDualConstraintCounterpart (∅ : Set α) f l A Z uBar Γ = ⊤ := by
  simp [linearDualConstraintCounterpart_apply]

private lemma mem_linearDualConstraintFeasible_iff_exists_mem_concaveDual {X : Set α}
    {l : α → ∀ i, β i → ℝ} {A : ∀ i, Matrix (β i) (γ i) ℝ} {Z : ∀ i, Set (γ i → ℝ)}
    {uBar : ∀ i, β i → ℝ} (hZ_ne : ∀ i, (Z i).Nonempty) {Γ : ℕ} {xpθ : α × (ι → ℝ) × ℝ} :
    xpθ ∈ linearDualConstraintFeasible X l A Z uBar Γ ↔
      ∃ v : ∀ i, β i → ℝ,
        (xpθ.1, xpθ.2.1, xpθ.2.2, v) ∈
          concaveDualConstraintFeasible X (fun i x u ↦ piDotPairing (β i) u (l x i))
            (fun _ ↦ Set.univ) A Z uBar Γ := by
  rw [mem_linearDualConstraintFeasible_iff]
  simp only [mem_concaveDualConstraintFeasible_iff]
  constructor
  · rintro ⟨hx, hp, hθ, hsum, hsupp⟩
    refine ⟨l xpθ.1, hx, hp, hθ, hsum, fun i ↦ ?_⟩
    have hconj := (VariationalAnalysis.concaveConjugate_linear_univ (piDotPairing (β i))
      (piDotPairing_flip_injective (β i)) (l xpθ.1 i) (l xpθ.1 i)).2
    rw [hconj, sub_zero, pairing_add_sub_pairing]
    exact hsupp i
  · rintro ⟨v, hx, hp, hθ, hsum, hdual⟩
    refine ⟨hx, hp, hθ, hsum, fun i ↦ ?_⟩
    have hi := hdual i
    have hconj := VariationalAnalysis.concaveConjugate_linear_univ (piDotPairing (β i))
      (piDotPairing_flip_injective (β i)) (l xpθ.1 i) (v i)
    have hne_bot : concaveConjugate (piDotPairing (β i))
        (fun u ↦ piDotPairing (β i) u (l xpθ.1 i)) Set.univ (v i) ≠ ⊥ := by
      intro hbot
      rw [hbot] at hi
      have hne1 : ((piDotPairing (β i) (uBar i) (v i) : EReal) +
          supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ v i)) ≠ ⊥ :=
        EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, supportFun_ne_bot_of_nonempty (hZ_ne i) _⟩
      have htop1 : (piDotPairing (β i) (uBar i) (v i) : EReal) +
          supportFun (piDotPairing (γ i)) (Z i) ((A i)ᵀ *ᵥ v i) - ⊥ = ⊤ := by
        rw [sub_eq_add_neg, EReal.neg_bot, EReal.add_top_of_ne_bot hne1]
      rw [htop1, EReal.top_sub_coe, top_le_iff] at hi
      exact EReal.coe_ne_top _ hi
    have hveq : v i = l xpθ.1 i := hconj.1.mp hne_bot
    rw [hveq, hconj.2, sub_zero, pairing_add_sub_pairing] at hi
    exact hi

/-- **Linear-uncertainty Fenchel-dualized constraint projection equality
(`\label{Theo:FenchelConstraint}` part 2)**:
for `g i x u = TauCeti.piDotPairing (β i) u (l x i)`, convex `Z i`,
`U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i`, `uBar i ∈ intrinsicInterior ℝ (U i)`, and `1 ≤ Γ`,
the first-coordinate projection of `linearDualConstraintFeasible` equals
`gammaConstraintFeasible`. -/
theorem fst_image_linearDualConstraintFeasible_eq
    (X : Set α) (l : α → ∀ i, β i → ℝ) (A : ∀ i, Matrix (β i) (γ i) ℝ)
    (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ) (hZ : ∀ i, Convex ℝ (Z i))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    Prod.fst '' linearDualConstraintFeasible X l A Z uBar Γ =
      gammaConstraintFeasible X (fun i x u ↦ piDotPairing (β i) u (l x i))
        (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ := by
  have huBar : ∀ i, uBar i ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i :=
    fun i ↦ intrinsicInterior_subset (huBar_int i)
  have hZ_ne : ∀ i, (Z i).Nonempty := fun i ↦ by obtain ⟨ζ, hζ, _⟩ := huBar i; exact ⟨ζ, hζ⟩
  have hri : ∀ i, (intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) ∩
      intrinsicInterior ℝ Set.univ).Nonempty :=
    fun i ↦ ⟨uBar i, huBar_int i, mem_intrinsicInterior_univ (uBar i)⟩
  have hconc := fst_image_concaveDualConstraintFeasible_eq X
    (fun i x u ↦ piDotPairing (β i) u (l x i)) (fun _ ↦ Set.univ) A Z uBar hZ
    (fun _ ↦ Set.subset_univ _) (fun x _ i ↦ concaveOn_piDotPairing (l x i)) hri huBar hΓ
  refine Eq.trans ?_ hconc
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x', p, θ⟩, hmem, rfl⟩
    obtain ⟨v, hv⟩ := (mem_linearDualConstraintFeasible_iff_exists_mem_concaveDual hZ_ne).mp hmem
    exact ⟨(x', p, θ, v), hv, rfl⟩
  · rintro ⟨⟨x', p, θ, v⟩, hmem, rfl⟩
    exact ⟨(x', p, θ), (mem_linearDualConstraintFeasible_iff_exists_mem_concaveDual hZ_ne).mpr
      ⟨v, hmem⟩, rfl⟩

/-- **Linear-uncertainty Fenchel-dualized constraint $\Gamma$-counterpart
(`\label{Theo:FenchelConstraint}` part 2)**:
for `g i x u = TauCeti.piDotPairing (β i) u (l x i)`, convex `Z i`,
`U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i`, `uBar i ∈ intrinsicInterior ℝ (U i)`, and `1 ≤ Γ`,
`gammaConstraintCounterpart` equals `linearDualConstraintCounterpart` in `EReal`. -/
theorem gammaConstraintCounterpart_eq_linearDual
    (X : Set α) (f : α → ℝ) (l : α → ∀ i, β i → ℝ) (A : ∀ i, Matrix (β i) (γ i) ℝ)
    (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ) (hZ : ∀ i, Convex ℝ (Z i))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaConstraintCounterpart X f (fun i x u ↦ piDotPairing (β i) u (l x i))
        (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ =
      linearDualConstraintCounterpart X f l A Z uBar Γ := by
  rw [gammaConstraintCounterpart_apply, linearDualConstraintCounterpart_apply,
    ← fst_image_linearDualConstraintFeasible_eq X l A Z uBar hZ huBar_int hΓ,
    iInf_fst_image_ereal]

/-- Real-valued `sInf` corollary of `gammaConstraintCounterpart_eq_linearDual` when the robust
constraint feasible set is nonempty and `f` is bounded below on it. -/
theorem sInf_gammaConstraintCounterpart_eq_sInf_linearDual
    {X : Set α} (f : α → ℝ) (l : α → ∀ i, β i → ℝ) (A : ∀ i, Matrix (β i) (γ i) ℝ)
    (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ) (hZ : ∀ i, Convex ℝ (Z i))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ)
    (hfeas : (gammaConstraintFeasible X (fun i x u ↦ piDotPairing (β i) u (l x i))
      (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ).Nonempty)
    (hbdd : BddBelow (f '' gammaConstraintFeasible X
      (fun i x u ↦ piDotPairing (β i) u (l x i))
      (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ)) :
    sInf (f '' gammaConstraintFeasible X (fun i x u ↦ piDotPairing (β i) u (l x i))
        (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ) =
      sInf ((fun xpθ : α × (ι → ℝ) × ℝ ↦ f xpθ.1) ''
        linearDualConstraintFeasible X l A Z uBar Γ) :=
  sInf_image_eq_sInf_of_fst_image_eq f
    (fst_image_linearDualConstraintFeasible_eq X l A Z uBar hZ huBar_int hΓ) hfeas hbdd

/-- **Domain-restricted linear-uncertainty Fenchel-dualized constraint projection equality**:
assuming `g i x u = TauCeti.piDotPairing (β i) u (l x i)` only on `x ∈ X` and
`u ∈ U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i`, with convex `Z i`,
`uBar i ∈ intrinsicInterior ℝ (U i)`, and `1 ≤ Γ`, the first-coordinate projection of
`linearDualConstraintFeasible` equals `gammaConstraintFeasible X g U uBar Γ`. -/
theorem fst_image_linearDualConstraintFeasible_eq_of_eqOn
    (X : Set α) (g : ∀ i, α → (β i → ℝ) → ℝ) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    (hg_eq : ∀ x ∈ X, ∀ i, ∀ u ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i,
      g i x u = piDotPairing (β i) u (l x i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    Prod.fst '' linearDualConstraintFeasible X l A Z uBar Γ =
      gammaConstraintFeasible X g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ := by
  have huBar : ∀ i, uBar i ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i :=
    fun i ↦ intrinsicInterior_subset (huBar_int i)
  exact (fst_image_linearDualConstraintFeasible_eq X l A Z uBar hZ huBar_int hΓ).trans
    (gammaConstraintFeasible_congr_of_eqOn huBar hg_eq Γ).symm

/-- **Domain-restricted linear-uncertainty Fenchel-dualized constraint $\Gamma$-counterpart**:
assuming `g i x u = TauCeti.piDotPairing (β i) u (l x i)` only on `x ∈ X` and
`u ∈ U i = (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i`, with convex `Z i`,
`uBar i ∈ intrinsicInterior ℝ (U i)`, and `1 ≤ Γ`, `gammaConstraintCounterpart X f g U uBar Γ`
equals `linearDualConstraintCounterpart X f l A Z uBar Γ` in `EReal`. -/
theorem gammaConstraintCounterpart_eq_linearDual_of_eqOn
    (X : Set α) (f : α → ℝ) (g : ∀ i, α → (β i → ℝ) → ℝ) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    (hg_eq : ∀ x ∈ X, ∀ i, ∀ u ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i,
      g i x u = piDotPairing (β i) u (l x i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ) :
    gammaConstraintCounterpart X f g (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ =
      linearDualConstraintCounterpart X f l A Z uBar Γ := by
  rw [gammaConstraintCounterpart_apply, linearDualConstraintCounterpart_apply,
    ← fst_image_linearDualConstraintFeasible_eq_of_eqOn X g l A Z uBar hZ huBar_int hg_eq hΓ,
    iInf_fst_image_ereal]

/-- Real-valued `sInf` corollary of `gammaConstraintCounterpart_eq_linearDual_of_eqOn` when the
robust constraint feasible set is nonempty and `f` is bounded below on it. -/
theorem sInf_gammaConstraintCounterpart_eq_sInf_linearDual_of_eqOn
    {X : Set α} (f : α → ℝ) (g : ∀ i, α → (β i → ℝ) → ℝ) (l : α → ∀ i, β i → ℝ)
    (A : ∀ i, Matrix (β i) (γ i) ℝ) (Z : ∀ i, Set (γ i → ℝ)) (uBar : ∀ i, β i → ℝ)
    (hZ : ∀ i, Convex ℝ (Z i))
    (huBar_int : ∀ i, uBar i ∈ intrinsicInterior ℝ ((fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i))
    (hg_eq : ∀ x ∈ X, ∀ i, ∀ u ∈ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i,
      g i x u = piDotPairing (β i) u (l x i))
    {Γ : ℕ} (hΓ : 1 ≤ Γ)
    (hfeas : (gammaConstraintFeasible X g
      (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ).Nonempty)
    (hbdd : BddBelow (f '' gammaConstraintFeasible X g
      (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ)) :
    sInf (f '' gammaConstraintFeasible X g
        (fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i) uBar Γ) =
      sInf ((fun xpθ : α × (ι → ℝ) × ℝ ↦ f xpθ.1) ''
        linearDualConstraintFeasible X l A Z uBar Γ) :=
  sInf_image_eq_sInf_of_fst_image_eq f
    (fst_image_linearDualConstraintFeasible_eq_of_eqOn X g l A Z uBar hZ huBar_int hg_eq hΓ)
    hfeas hbdd

end LinearDual

/-! ### Section 5: Concrete `Fin 2`, `Γ = 1` non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness on `Fin 2` at budget `Γ = 1` for a genuinely nonlinear concave uncertain
constraint satisfying `\label{Ass:General}`: for `X = {![1, 0], ![0, 1]}`, `f x = x 0 + 10 * x 1`,
`uBar i = ![0]`, `A i = 1`, `Z i = Set.Icc (-1) 1`,
`g 0 x u = -3 * (u 0 - x 0)^2 + 2 * x 0`, and `g 1 x u = -(u 0 - x 1)^2 - 1`, the cheaper point
`![1, 0]` (`f = 1`) is nominally feasible (`-2 ≤ 0`) yet cut off at `Γ = 1` (`1 > 0`), leaving
`![0, 1]` (`f = 10`) feasible so `gammaConstraintCounterpart = remodelConstraintCounterpart =
concaveDualConstraintCounterpart = 10`. -/
theorem fin2_concave_constraint_witness :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + 10 * x 1
    let uBar : ∀ _ : Fin 2, Fin 1 → ℝ := fun _ ↦ ![0]
    let A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Z : ∀ _ : Fin 2, Set (Fin 1 → ℝ) := fun _ ↦ Set.Icc (-1) 1
    let U : ∀ _ : Fin 2, Set (Fin 1 → ℝ) := fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i
    let g : Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ :=
      ![fun x u ↦ -3 * (u 0 - x 0) ^ 2 + 2 * x 0, fun x u ↦ -(u 0 - x 1) ^ 2 - 1]
    (∀ i : Fin 2, Convex ℝ (Z i)) ∧
      (∀ x ∈ X, ∀ i : Fin 2, ConcaveOn ℝ (U i) (g i x)) ∧
      (∀ i : Fin 2, uBar i ∈ intrinsicInterior ℝ (U i)) ∧
      f ![1, 0] = 1 ∧ f ![0, 1] = 10 ∧
      (∑ i : Fin 2, g i ![1, 0] (uBar i)) = -2 ∧
      (![1, 0] : Fin 2 → ℝ) ∈ gammaConstraintFeasible X g U uBar 0 ∧
      (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦ S.card ≤ 1),
        gammaSubsetObj g U uBar S ![1, 0]) = 1 ∧
      (![1, 0] : Fin 2 → ℝ) ∉ gammaConstraintFeasible X g U uBar 1 ∧
      (![0, 1] : Fin 2 → ℝ) ∈ gammaConstraintFeasible X g U uBar 1 ∧
      gammaConstraintCounterpart X f g U uBar 1 = 10 ∧
      remodelConstraintCounterpart X f g U uBar 1 = 10 ∧
      concaveDualConstraintCounterpart X f g U A Z uBar 1 = 10 := by
  intro X f uBar A Z U g
  have huBar_zero : ∀ i : Fin 2, uBar i = 0 := fun _ ↦ by ext j; fin_cases j; simp [uBar]
  have hU_eq : ∀ i : Fin 2, U i = Set.Icc (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ 1) :=
    fun i ↦ by ext u; simp [U, huBar_zero i, A, Z, Pi.le_def]
  have hZ : ∀ i : Fin 2, Convex ℝ (Z i) := fun _ ↦ convex_Icc (-1) 1
  have hg : ∀ x ∈ X, ∀ i : Fin 2, ConcaveOn ℝ (U i) (g i x) := fun x _ i ↦ by
    have hU_conv : Convex ℝ (U i) := by rw [hU_eq i]; exact convex_Icc _ _
    fin_cases i
    · simpa [g] using concaveOn_neg_mul_sq_sub_add hU_conv (by norm_num : (0 : ℝ) ≤ 3)
        (x 0) (2 * x 0)
    · simpa [g, sub_eq_add_neg] using concaveOn_neg_mul_sq_sub_add hU_conv
        (by norm_num : (0 : ℝ) ≤ 1) (x 1) (-1)
  have huBar_int : ∀ i : Fin 2, uBar i ∈ intrinsicInterior ℝ (U i) := fun i ↦ by
    rw [hU_eq i]
    exact mem_intrinsicInterior_Icc_fin1 (by norm_num [uBar]) (by norm_num [uBar])
  have huBar : ∀ i : Fin 2, uBar i ∈ U i := fun i ↦ intrinsicInterior_subset (huBar_int i)
  have hf1 : f ![1, 0] = 1 := by norm_num [f]
  have hf2 : f ![0, 1] = 10 := by norm_num [f]
  have hnom1 : (∑ i : Fin 2, g i ![1, 0] (uBar i)) = -2 := by
    rw [Fin.sum_univ_two]; norm_num [g, uBar]
  have hnom2 : (∑ i : Fin 2, g i ![0, 1] (uBar i)) = -2 := by
    rw [Fin.sum_univ_two]; norm_num [g, uBar]
  have hsup_quad : ∀ {k : ℝ} (hk : 0 ≤ k) {c d : ℝ}, c = 0 ∨ c = 1 →
      gammaTermSup (fun (_ : Unit) (u : Fin 1 → ℝ) ↦ -k * (u 0 - c) ^ 2 + d)
        (Set.Icc (-1 : Fin 1 → ℝ) 1) () = (d : EReal) := fun {k} hk {c d} hc ↦ by
    refine le_antisymm ?_ ?_
    · rw [gammaTermSup_apply]
      refine iSup₂_le fun u _ ↦ EReal.coe_le_coe_iff.mpr ?_
      have hsq : 0 ≤ k * (u 0 - c) ^ 2 := mul_nonneg hk (sq_nonneg _)
      linarith
    · have hmem : (fun _ : Fin 1 ↦ c) ∈ Set.Icc (-1 : Fin 1 → ℝ) 1 := by
        rcases hc with rfl | rfl <;>
          exact ⟨fun j ↦ by fin_cases j; norm_num, fun j ↦ by fin_cases j; norm_num⟩
      have hle := le_gammaTermSup
        (fun (_ : Unit) (u : Fin 1 → ℝ) ↦ -k * (u 0 - c) ^ 2 + d) hmem ()
      have hval : -k * (c - c) ^ 2 + d = d := by ring
      rwa [hval] at hle
  have hdev_quad : ∀ (i : Fin 2) (x : Fin 2 → ℝ) {k c d nom : ℝ}, 0 ≤ k →
      c = 0 ∨ c = 1 →
      (∀ u : Fin 1 → ℝ, g i x u = -k * (u 0 - c) ^ 2 + d) →
      g i x (uBar i) = nom →
      gammaDeviation (g i) (U i) (uBar i) x = ((d - nom : ℝ) : EReal) := by
    intro i x k c d nom hk hc hg_eq hnom_eq
    have hsup_eq : gammaTermSup (g i) (U i) x = (d : EReal) := by
      have hsub : gammaTermSup (g i) (U i) x =
          gammaTermSup (fun (_ : Unit) (u : Fin 1 → ℝ) ↦ -k * (u 0 - c) ^ 2 + d)
            (Set.Icc (-1 : Fin 1 → ℝ) 1) () := by
        rw [gammaTermSup_apply, gammaTermSup_apply, hU_eq i]
        exact iSup_congr fun u ↦ iSup_congr fun _ ↦ congrArg Real.toEReal (hg_eq u)
      exact hsub.trans (hsup_quad hk hc)
    rw [gammaDeviation_apply, hsup_eq, hnom_eq, ← EReal.coe_sub]
  have hdev1 : ∀ i : Fin 2, gammaDeviation (g i) (U i) (uBar i) ![1, 0] =
      ((![3, 0] i : ℝ) : EReal) := fun i ↦ by
    fin_cases i
    · exact (hdev_quad 0 ![1, 0] (k := 3) (c := 1) (d := 2) (nom := -1)
        (by norm_num) (Or.inr rfl) (fun u ↦ by simp [g]) (by norm_num [g, uBar])).trans
        (congrArg Real.toEReal (by change (2 - (-1 : ℝ)) = 3; norm_num))
    · exact (hdev_quad 1 ![1, 0] (k := 1) (c := 0) (d := -1) (nom := -1)
        (by norm_num) (Or.inl rfl) (fun u ↦ by simp [g]; ring) (by norm_num [g, uBar])).trans
        (congrArg Real.toEReal (by change (-1 - (-1 : ℝ)) = 0; norm_num))
  have hdev2 : ∀ i : Fin 2, gammaDeviation (g i) (U i) (uBar i) ![0, 1] =
      ((![0, 1] i : ℝ) : EReal) := fun i ↦ by
    fin_cases i
    · exact (hdev_quad 0 ![0, 1] (k := 3) (c := 0) (d := 0) (nom := 0)
        (by norm_num) (Or.inl rfl) (fun u ↦ by simp [g]) (by norm_num [g, uBar])).trans
        (congrArg Real.toEReal (by change (0 - (0 : ℝ)) = 0; norm_num))
    · exact (hdev_quad 1 ![0, 1] (k := 1) (c := 1) (d := -1) (nom := -2)
        (by norm_num) (Or.inr rfl) (fun u ↦ by simp [g]; ring) (by norm_num [g, uBar])).trans
        (congrArg Real.toEReal (by change (-1 - (-2 : ℝ)) = 1; norm_num))
  have hfeas0 : (![1, 0] : Fin 2 → ℝ) ∈ gammaConstraintFeasible X g U uBar 0 := by
    rw [gammaConstraintFeasible_zero]
    exact ⟨Or.inl rfl, by linarith⟩
  have hworst1 : (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦ S.card ≤ 1),
      gammaSubsetObj g U uBar S ![1, 0]) = 1 := by
    rw [gammaSubsetObj_sup_fin2_unit_eq huBar (by norm_num) hdev1, hnom1]
    exact congrArg Real.toEReal (by norm_num)
  have hworst2 : (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦ S.card ≤ 1),
      gammaSubsetObj g U uBar S ![0, 1]) = -1 := by
    rw [gammaSubsetObj_sup_fin2_unit_eq huBar le_rfl hdev2, hnom2]
    exact congrArg Real.toEReal (by norm_num)
  have hnot1 : (![1, 0] : Fin 2 → ℝ) ∉ gammaConstraintFeasible X g U uBar 1 := by
    rw [mem_gammaConstraintFeasible_iff, hworst1]
    rintro ⟨_, h⟩
    rw [← EReal.coe_one, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
    norm_num at h
  have hfeas1 : (![0, 1] : Fin 2 → ℝ) ∈ gammaConstraintFeasible X g U uBar 1 := by
    rw [mem_gammaConstraintFeasible_iff, hworst2]
    refine ⟨Or.inr rfl, ?_⟩
    rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    norm_num
  have hset : gammaConstraintFeasible X g U uBar 1 = {![0, 1]} := by
    ext x
    constructor
    · intro hx
      rcases (mem_gammaConstraintFeasible_iff.mp hx).1 with rfl | rfl
      · exact absurd hx hnot1
      · rfl
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hfeas1
  have hgamma : gammaConstraintCounterpart X f g U uBar 1 = 10 := by
    rw [gammaConstraintCounterpart_apply, hset, iInf_singleton, hf2]
    exact congrArg Real.toEReal (by norm_num)
  exact ⟨hZ, hg, huBar_int, hf1, hf2, hnom1, hfeas0, hworst1, hnot1, hfeas1, hgamma,
    (gammaConstraintCounterpart_eq_remodel X f g U uBar huBar (le_refl 1)).symm.trans hgamma,
    (gammaConstraintCounterpart_eq_concaveDual_of_mem_ri X f g A Z uBar hZ hg huBar_int
      (le_refl 1)).symm.trans hgamma⟩

/-- Non-vacuity witness on `Fin 2` at budget `Γ = 1` for a linear-uncertainty constraint
`g i x u = piDotPairing (Fin 1) u (l x i)` satisfying `\label{Ass:GeneralLinear}`: with
`X = {![1, 0], ![0, 1]}`, `f x = x 0 + 10 * x 1`, `l x i = ![x i]`, `uBar i = ![-1]`,
`A i = 1`, `Z = ![Set.Icc (-3) 3, Set.Icc (-1) 1]`, the cheaper point `![1, 0]` (`f = 1`) is
nominally feasible (`-1 ≤ 0`) yet cut off at `Γ = 1` (`2 > 0`), leaving `![0, 1]` (`f = 10`)
feasible so `gammaConstraintCounterpart = remodelConstraintCounterpart =
linearDualConstraintCounterpart = 10`. -/
theorem fin2_linear_constraint_witness :
    let X : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + 10 * x 1
    let l : (Fin 2 → ℝ) → ∀ _ : Fin 2, Fin 1 → ℝ := fun x i _ ↦ x i
    let g : Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ := fun i x u ↦ piDotPairing (Fin 1) u (l x i)
    let uBar : ∀ _ : Fin 2, Fin 1 → ℝ := fun _ ↦ ![-1]
    let A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Z : ∀ _ : Fin 2, Set (Fin 1 → ℝ) := ![Set.Icc (-3) 3, Set.Icc (-1) 1]
    let U : ∀ _ : Fin 2, Set (Fin 1 → ℝ) := fun i ↦ (fun ζ ↦ uBar i + A i *ᵥ ζ) '' Z i
    (∀ i : Fin 2, Convex ℝ (Z i)) ∧
      (∀ i : Fin 2, uBar i ∈ intrinsicInterior ℝ (U i)) ∧
      f ![1, 0] = 1 ∧ f ![0, 1] = 10 ∧
      (∑ i : Fin 2, g i ![1, 0] (uBar i)) = -1 ∧
      (![1, 0] : Fin 2 → ℝ) ∈ gammaConstraintFeasible X g U uBar 0 ∧
      (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦ S.card ≤ 1),
        gammaSubsetObj g U uBar S ![1, 0]) = 2 ∧
      (![1, 0] : Fin 2 → ℝ) ∉ gammaConstraintFeasible X g U uBar 1 ∧
      (![0, 1] : Fin 2 → ℝ) ∈ gammaConstraintFeasible X g U uBar 1 ∧
      gammaConstraintCounterpart X f g U uBar 1 = 10 ∧
      remodelConstraintCounterpart X f g U uBar 1 = 10 ∧
      linearDualConstraintCounterpart X f l A Z uBar 1 = 10 := by
  intro X f l g uBar A Z U
  have hZ : ∀ i : Fin 2, Convex ℝ (Z i) := fun i ↦ by fin_cases i <;> exact convex_Icc _ _
  have hU_eq : ∀ i : Fin 2, U i = Set.Icc (fun _ : Fin 1 ↦ (-1 : ℝ) - ![3, 1] i)
      (fun _ : Fin 1 ↦ (-1 : ℝ) + ![3, 1] i) := fun i ↦ by
    ext u
    fin_cases i
    · constructor
      · rintro ⟨ζ, hζ, rfl⟩
        exact ⟨fun j ↦ by fin_cases j; have := hζ.1 0; simp [A, uBar] at this ⊢; linarith,
          fun j ↦ by fin_cases j; have := hζ.2 0; simp [A, uBar] at this ⊢; linarith⟩
      · intro hu
        refine ⟨u - uBar 0, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, by simp [A]⟩
        · fin_cases j; have := hu.1 0; simp [uBar] at this ⊢; linarith
        · fin_cases j; have := hu.2 0; simp [uBar] at this ⊢; linarith
    · constructor
      · rintro ⟨ζ, hζ, rfl⟩
        exact ⟨fun j ↦ by fin_cases j; have := hζ.1 0; simp [A, uBar] at this ⊢; linarith,
          fun j ↦ by fin_cases j; have := hζ.2 0; simp [A, uBar] at this ⊢; linarith⟩
      · intro hu
        refine ⟨u - uBar 1, ⟨fun j ↦ ?_, fun j ↦ ?_⟩, by simp [A]⟩
        · fin_cases j; have := hu.1 0; simp [uBar] at this ⊢; linarith
        · fin_cases j; have := hu.2 0; simp [uBar] at this ⊢; linarith
  have huBar_int : ∀ i : Fin 2, uBar i ∈ intrinsicInterior ℝ (U i) := fun i ↦ by
    rw [hU_eq i]
    fin_cases i
    · exact mem_intrinsicInterior_Icc_fin1 (by norm_num [uBar]) (by norm_num [uBar])
    · exact mem_intrinsicInterior_Icc_fin1 (by norm_num [uBar]) (by norm_num [uBar])
  have huBar : ∀ i : Fin 2, uBar i ∈ U i := fun i ↦ intrinsicInterior_subset (huBar_int i)
  have hf1 : f ![1, 0] = 1 := by norm_num [f]
  have hf2 : f ![0, 1] = 10 := by norm_num [f]
  have hnom1 : (∑ i : Fin 2, g i ![1, 0] (uBar i)) = -1 := by
    rw [Fin.sum_univ_two]; simp [g, TauCeti.piDotPairing_apply, l, uBar]
  have hnom2 : (∑ i : Fin 2, g i ![0, 1] (uBar i)) = -1 := by
    rw [Fin.sum_univ_two]; simp [g, TauCeti.piDotPairing_apply, l, uBar]
  have hdev_eq : ∀ x ∈ X, ∀ i : Fin 2,
      gammaDeviation (g i) (U i) (uBar i) x = (((![3, 1] i * x i : ℝ) : EReal)) := by
    intro x hx i
    have hx_nonneg : 0 ≤ x i := by rcases hx with rfl | rfl <;> fin_cases i <;> norm_num
    have hsup : gammaTermSup (g i) (U i) x =
        ((((-1 + ![3, 1] i) * x i : ℝ) : EReal)) := by
      refine le_antisymm ?_ ?_
      · rw [gammaTermSup_apply]
        refine iSup₂_le fun u hu ↦ EReal.coe_le_coe_iff.mpr ?_
        rw [hU_eq i] at hu
        have hu2 : u 0 ≤ -1 + ![3, 1] i := hu.2 0
        simp only [g, TauCeti.piDotPairing_apply, l, Fin.sum_univ_one]
        exact mul_le_mul_of_nonneg_right hu2 hx_nonneg
      · have hmem : (fun _ : Fin 1 ↦ (-1 : ℝ) + ![3, 1] i) ∈ U i := by
          rw [hU_eq i]
          refine ⟨fun _ ↦ ?_, fun _ ↦ le_rfl⟩
          fin_cases i <;> norm_num
        simpa [g, TauCeti.piDotPairing_apply, l] using le_gammaTermSup (g i) hmem x
    rw [gammaDeviation_apply, hsup, ← EReal.coe_sub]
    congr 1
    simp only [g, TauCeti.piDotPairing_apply, l, uBar, Fin.sum_univ_one, Matrix.cons_val_zero]
    ring
  have hdev1 : ∀ i : Fin 2, gammaDeviation (g i) (U i) (uBar i) ![1, 0] =
      ((![3, 0] i : ℝ) : EReal) := fun i ↦ by
    rw [hdev_eq ![1, 0] (Or.inl rfl) i]; fin_cases i <;> simp
  have hdev2 : ∀ i : Fin 2, gammaDeviation (g i) (U i) (uBar i) ![0, 1] =
      ((![0, 1] i : ℝ) : EReal) := fun i ↦ by
    rw [hdev_eq ![0, 1] (Or.inr rfl) i]; fin_cases i <;> simp
  have hfeas0 : (![1, 0] : Fin 2 → ℝ) ∈ gammaConstraintFeasible X g U uBar 0 := by
    rw [gammaConstraintFeasible_zero]
    exact ⟨Or.inl rfl, by linarith⟩
  have hworst1 : (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦ S.card ≤ 1),
      gammaSubsetObj g U uBar S ![1, 0]) = 2 := by
    rw [gammaSubsetObj_sup_fin2_unit_eq huBar (by norm_num) hdev1, hnom1]
    exact congrArg Real.toEReal (by norm_num)
  have hworst2 : (⨆ S ∈ Finset.univ.powerset.filter (fun S : Finset (Fin 2) ↦ S.card ≤ 1),
      gammaSubsetObj g U uBar S ![0, 1]) = 0 := by
    rw [gammaSubsetObj_sup_fin2_unit_eq huBar le_rfl hdev2, hnom2]
    exact congrArg Real.toEReal (by norm_num)
  have hnot1 : (![1, 0] : Fin 2 → ℝ) ∉ gammaConstraintFeasible X g U uBar 1 := by
    rw [mem_gammaConstraintFeasible_iff, hworst1]
    rintro ⟨_, h⟩
    rw [← EReal.coe_zero] at h
    have h' : (2 : ℝ) ≤ 0 := EReal.coe_le_coe_iff.mp h
    norm_num at h'
  have hfeas1 : (![0, 1] : Fin 2 → ℝ) ∈ gammaConstraintFeasible X g U uBar 1 := by
    rw [mem_gammaConstraintFeasible_iff, hworst2]
    exact ⟨Or.inr rfl, le_rfl⟩
  have hset : gammaConstraintFeasible X g U uBar 1 = {![0, 1]} := by
    ext x
    constructor
    · intro hx
      rcases (mem_gammaConstraintFeasible_iff.mp hx).1 with rfl | rfl
      · exact absurd hx hnot1
      · rfl
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hfeas1
  have hgamma : gammaConstraintCounterpart X f g U uBar 1 = 10 := by
    rw [gammaConstraintCounterpart_apply, hset, iInf_singleton, hf2]
    exact congrArg Real.toEReal (by norm_num)
  exact ⟨hZ, huBar_int, hf1, hf2, hnom1, hfeas0, hworst1, hnot1, hfeas1, hgamma,
    (gammaConstraintCounterpart_eq_remodel X f g U uBar huBar (le_refl 1)).symm.trans hgamma,
    (gammaConstraintCounterpart_eq_linearDual X f l A Z uBar hZ huBar_int
      (le_refl 1)).symm.trans hgamma⟩

end NonVacuityWitnesses

end Papers.arxiv_2304_01688
