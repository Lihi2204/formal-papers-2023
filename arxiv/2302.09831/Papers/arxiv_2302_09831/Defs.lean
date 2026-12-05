module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Pethick, Puya Latafat, Panagiotis Patrinos, Olivier Fercoq, and Volkan Cevher, "Escaping
limit cycles: Global convergence for constrained nonconvex-nonconcave minimax problems",
arXiv:2302.09831, https://arxiv.org/abs/2302.09831. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus

/-!
# Structured Inclusions, Weak Minty Variational Inequality, and Foundational Lemmas

Foundational definitions, operator identities, and optimality bridges for the structured
monotone-plus-Lipschitz inclusion problem $0 \in A(z) + F(z)$ under the weak Minty variational
inequality (W-MVI) condition, formalizing Section 2 and Appendix A of
Pethick–Latafat–Patrinos–Fercoq–Cevher (`arXiv:2302.09831`):

- **Comonotonicity and maximal (co)monotonicity**: `IsSetComonotone`, `IsMaximalComonotone`,
  `IsMaximalStronglyMonotone`, inversion dualities with `IsSetStronglyMonotone` and
  `IsCocoercive`, graph-maximality equivalences, and the Hilbert-space resolvent equivalence.
- **Residual operator `H = I - γ F` and Lemma A.1**: `idSubSmul`, two-point and global
  cocoercivity equivalences (`lipschitzWith_one_iff_isCocoercive_half`,
  `isCocoercive_inv_one_add_id_sub_smul`, `isCocoercive_id_sub_smul_of_lipschitzWith`,
  `half_mul_norm_sub_sq_le_inner_of_norm_sub_le`), and strong monotonicity and lower norm bounds
  (`isStronglyMonotoneOperator_id_sub_smul`, `one_sub_mul_norm_sub_le_norm_id_sub_smul`,
  `one_sub_mul_norm_sub_le_of_norm_sub_le`).
- **Structured inclusions, Weak MVI, and forward-backward step**: `structuredOp`,
  `SatisfiesWeakMVIAt`, `SatisfiesWeakMVI`, `SatisfiesWeakMVIOn`,
  `IsSetComonotone.satisfiesWeakMVI`, `fbOp`, `mem_structuredOp_fbOp`, `fbOp_fixedPt_iff`, and
  `lipschitzWith_fbOp`.
- **Minimax and $N$-player game examples**: `IsMinimaxSaddleOn`, `IsMinimaxSaddle`,
  `minimaxMonotoneOp`, `minimaxGradientOp`, `IsNashEquilibrium`, `gameMonotoneOp`,
  `gameGradientOp`, maximal monotonicity and proximal-resolvent formulas, and first-order
  optimality links to `zeroSet (structuredOp A F)`.
- **Standing-assumption non-vacuity witness**: a concrete 2D non-monotone Lipschitz operator
  `nonmonotoneRotationOp` constrained to the unit Euclidean closed ball, satisfying
  `IsMaximalMonotone`, `LipschitzWith`, and `SatisfiesWeakMVI` with `-1 / (2 * L) < ρ < 0`.

## Main declarations

- `IsSetComonotone`, `IsMaximalComonotone`, `IsMaximalStronglyMonotone`,
  `isFirmlyNonexpansive_resolvent_iff_isMaximalMonotone`
- `lipschitzWith_one_iff_isCocoercive_half`, `isCocoercive_id_sub_smul_of_lipschitzWith`,
  `isCocoercive_inv_one_add_id_sub_smul`, `half_mul_norm_sub_sq_le_inner_of_norm_sub_le`,
  `isStronglyMonotoneOperator_id_sub_smul`, `one_sub_mul_norm_sub_le_norm_id_sub_smul`,
  `one_sub_mul_norm_sub_le_of_norm_sub_le`
- `structuredOp`, `SatisfiesWeakMVIAt`, `SatisfiesWeakMVI`, `SatisfiesWeakMVIOn`,
  `IsSetComonotone.satisfiesWeakMVI`, `idSubSmul`, `fbOp`, `mem_structuredOp_fbOp`,
  `fbOp_fixedPt_iff`, `lipschitzWith_fbOp`, `norm_fbOp_sub_le`
- `IsMinimaxSaddleOn`, `IsMinimaxSaddle`, `minimaxMonotoneOp`, `minimaxGradientOp`,
  `IsMinimaxSaddle.mem_zeroSet_structuredOp`, `isMinimaxSaddle_iff_mem_zeroSet_structuredOp`,
  `IsNashEquilibrium`, `gameMonotoneOp`, `gameGradientOp`,
  `IsNashEquilibrium.mem_zeroSet_structuredOp`, `isNashEquilibrium_iff_mem_zeroSet_structuredOp`
- `nonmonotoneRotationOp`, `exists_nonmonotone_weakMVI_witness`

## Source correspondence

- `\label{sec:auxiliary}` (`TeX/ICLRText/Supp/Proofs/Lemmas.tex`): `IsSetComonotone`,
  `IsMaximalComonotone`, `IsMaximalStronglyMonotone`,
  `isFirmlyNonexpansive_resolvent_iff_isMaximalMonotone`, and `\label{lem:H}`.
- `\label{sec:setup}` (`TeX/ICLRText/Sections/Setup.tex`): `\label{eq:StrucIncl}` (`structuredOp`),
  `\label{ass:basic:Struct}` / `\label{ass:Minty:Struct}` (`SatisfiesWeakMVI`), `\label{ex:minimax}`
  (`IsMinimaxSaddle`, `minimaxMonotoneOp`, `minimaxGradientOp`), and `\label{ex:game}`
  (`IsNashEquilibrium`, `gameMonotoneOp`, `gameGradientOp`).
- `\label{eq:1}` (`TeX/ICLRText/Supp/Proofs/StructProof.tex`): `idSubSmul`, `fbOp`,
  `mem_structuredOp_fbOp`, `fbOp_fixedPt_iff`, `lipschitzWith_fbOp`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2302_09831

open MonotoneOperator

/-! ### Comonotonicity and Maximal (Co)monotonicity (Appendix A) -/

section Comonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *$\rho$-comonotone* if
$\rho \|u - v\|^2 \le \langle x - y, u - v \rangle$ for all $(x, u), (y, v) \in \mathrm{gra}(A)$. -/
def IsSetComonotone (ρ : ℝ) (A : H → Set H) : Prop :=
  ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ρ * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ
theorem isSetComonotone_def (ρ : ℝ) (A : H → Set H) :
    IsSetComonotone ρ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ρ * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl
@[simp, grind =]
theorem isSetComonotone_iff {ρ : ℝ} {A : H → Set H} :
    IsSetComonotone ρ A ↔
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ρ * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl
/-- Comonotonicity is antitone in the modulus $\rho$. -/
theorem IsSetComonotone.mono {ρ₁ ρ₂ : ℝ} {A : H → Set H}
    (hA : IsSetComonotone ρ₂ A) (hρ : ρ₁ ≤ ρ₂) : IsSetComonotone ρ₁ A :=
  fun _ _ _ _ hu hv ↦ (mul_le_mul_of_nonneg_right hρ (sq_nonneg _)).trans (hA hu hv)
/-- $0$-comonotonicity coincides with monotonicity `IsSetMonotone`. -/
theorem isSetComonotone_zero_iff {A : H → Set H} : IsSetComonotone 0 A ↔ IsSetMonotone A := by
  simp only [isSetComonotone_iff, zero_mul, isSetMonotone_iff]
/-- Every $\rho$-comonotone operator with $\rho \ge 0$ is monotone. -/
theorem IsSetComonotone.isSetMonotone {ρ : ℝ} {A : H → Set H}
    (hA : IsSetComonotone ρ A) (hρ : 0 ≤ ρ) : IsSetMonotone A :=
  isSetComonotone_zero_iff.mp (hA.mono hρ)
/-- Relational inversion duality: $A^{-1}$ is $\rho$-comonotone iff $A$ is
$\rho$-strongly monotone. -/
theorem isSetComonotone_opInv_iff {ρ : ℝ} {A : H → Set H} :
    IsSetComonotone ρ (opInv A) ↔ IsSetStronglyMonotone ρ A := by
  simp only [isSetComonotone_iff, mem_opInv_iff, isSetStronglyMonotone_iff]
  refine ⟨fun h x y u v hu hv ↦ ?_, fun h x y u v hu hv ↦ ?_⟩ <;>
    · rw [real_inner_comm]; exact h hu hv
/-- Relational inversion duality: $A^{-1}$ is $\rho$-strongly monotone iff $A$ is
$\rho$-comonotone. -/
theorem isSetStronglyMonotone_opInv_iff {ρ : ℝ} {A : H → Set H} :
    IsSetStronglyMonotone ρ (opInv A) ↔ IsSetComonotone ρ A := by
  simpa only [opInv_opInv] using (isSetComonotone_opInv_iff (ρ := ρ) (A := opInv A)).symm
/-- Single-valued lift characterization: `ofFun F` is $\rho$-comonotone iff $F$ is
$\rho$-cocoercive. -/
theorem isSetComonotone_ofFun_iff {ρ : ℝ} {F : H → H} :
    IsSetComonotone ρ (ofFun F) ↔ IsCocoercive ρ F := by
  simp only [isSetComonotone_iff, mem_ofFun_iff, isCocoercive_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y u v hu hv ↦ ?_⟩
  · rw [real_inner_comm]; exact h rfl rfl
  · subst hu; subst hv; rw [real_inner_comm]; exact h x y
/-- Positive scaling of a $\rho$-comonotone operator by $\gamma > 0$ is
$(\rho / \gamma)$-comonotone. -/
theorem IsSetComonotone.opSmul {γ ρ : ℝ} {A : H → Set H}
    (hA : IsSetComonotone ρ A) (hγ : 0 < γ) : IsSetComonotone (ρ / γ) (opSmul γ A) := by
  rintro x y _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow, real_inner_smul_right]
  have hle := mul_le_mul_of_nonneg_left (hA hu hv) hγ.le
  have hrew : (ρ / γ) * (γ ^ 2 * ‖u - v‖ ^ 2) = γ * (ρ * ‖u - v‖ ^ 2) := by
    field_simp [hγ.ne']
  rwa [hrew]

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *maximally $\rho$-comonotone* if it is
$\rho$-comonotone and every pair $(x, u)$ comonotonically related to $\mathrm{gra}(A)$ belongs to
$\mathrm{gra}(A)$. -/
def IsMaximalComonotone (ρ : ℝ) (A : H → Set H) : Prop :=
  IsSetComonotone ρ A ∧
    ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ A y → ρ * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ A x
theorem isMaximalComonotone_def (ρ : ℝ) (A : H → Set H) :
    IsMaximalComonotone ρ A ↔
      IsSetComonotone ρ A ∧
        ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ A y → ρ * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ A x :=
  Iff.rfl
@[grind =]
theorem isMaximalComonotone_iff {ρ : ℝ} {A : H → Set H} :
    IsMaximalComonotone ρ A ↔
      IsSetComonotone ρ A ∧
        ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ A y → ρ * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ A x :=
  Iff.rfl
/-- Every maximally $\rho$-comonotone operator is $\rho$-comonotone. -/
theorem IsMaximalComonotone.isSetComonotone {ρ : ℝ} {A : H → Set H}
    (hA : IsMaximalComonotone ρ A) : IsSetComonotone ρ A := hA.1
/-- Maximality criterion for $\rho$-comonotone operators. -/
theorem IsMaximalComonotone.mem_of_comonotone {ρ : ℝ} {A : H → Set H}
    (hA : IsMaximalComonotone ρ A) {x u : H}
    (h : ∀ ⦃y v : H⦄, v ∈ A y → ρ * ‖u - v‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) : u ∈ A x := hA.2 x u h
/-- Maximal $0$-comonotonicity coincides with maximal monotonicity `IsMaximalMonotone`. -/
theorem isMaximalComonotone_zero_iff {A : H → Set H} :
    IsMaximalComonotone 0 A ↔ IsMaximalMonotone A := by
  simp only [isMaximalComonotone_iff, isMaximalMonotone_iff, isSetComonotone_zero_iff, zero_mul]

/-- Equivalence between `IsMaximalComonotone ρ A` and having no proper $\rho$-comonotone extension
of $\mathrm{gra}(A)$. -/
theorem isMaximalComonotone_iff_graph_maximal {ρ : ℝ} {A : H → Set H} :
    IsMaximalComonotone ρ A ↔
      IsSetComonotone ρ A ∧
        ∀ B : H → Set H, IsSetComonotone ρ B → (∀ x, A x ⊆ B x) → B = A := by
  classical
  refine ⟨fun ⟨hA, hmax⟩ ↦ ⟨hA, fun B hB hsub ↦ funext fun x ↦ Set.Subset.antisymm
      (fun u hu ↦ hmax x u fun y v hv ↦ hB hu (hsub y hv)) (hsub x)⟩,
    fun ⟨hA, hmax⟩ ↦ ⟨hA, fun x u hrel ↦ ?_⟩⟩
  let B : H → Set H := fun y ↦ if y = x then insert u (A x) else A y
  have hBy : ∀ {y v : H}, v ∈ B y ↔ (y = x ∧ v = u) ∨ v ∈ A y := fun {y v} ↦ by
    by_cases hy : y = x
    · subst hy; simp [B]
    · simp [B, hy]
  have hB : IsSetComonotone ρ B := by
    intro y₁ y₂ v₁ v₂ hv₁ hv₂
    have hswap : ∀ ⦃y v : H⦄, v ∈ A y → ρ * ‖v - u‖ ^ 2 ≤ ⟪y - x, v - u⟫_ℝ := fun y v hv ↦ by
      rw [show y - x = -(x - y) by abel, show v - u = -(u - v) by abel, norm_neg, inner_neg_left,
        inner_neg_right, neg_neg]
      exact hrel hv
    rcases hBy.mp hv₁ with ⟨hy₁, rfl⟩ | hv₁' <;> rcases hBy.mp hv₂ with ⟨hy₂, rfl⟩ | hv₂'
    · rw [hy₁, hy₂]; simp
    · rw [hy₁]; exact hrel hv₂'
    · rw [hy₂]; exact hswap hv₁'
    · exact hA hv₁' hv₂'
  have hsub : ∀ y, A y ⊆ B y := fun y v hv ↦ hBy.mpr (Or.inr hv)
  have hmem : u ∈ B x := hBy.mpr (Or.inl ⟨rfl, rfl⟩)
  rwa [hmax B hB hsub] at hmem

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is *maximally $\rho$-strongly monotone* (or
maximally $\rho$-monotone) if it is $\rho$-strongly monotone and no proper extension of
$\mathrm{gra}(A)$ is $\rho$-strongly monotone. -/
def IsMaximalStronglyMonotone (ρ : ℝ) (A : H → Set H) : Prop :=
  IsSetStronglyMonotone ρ A ∧
    ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ A y → ρ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ A x
theorem isMaximalStronglyMonotone_def (ρ : ℝ) (A : H → Set H) :
    IsMaximalStronglyMonotone ρ A ↔
      IsSetStronglyMonotone ρ A ∧
        ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ A y → ρ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ A x :=
  Iff.rfl
@[grind =]
theorem isMaximalStronglyMonotone_iff {ρ : ℝ} {A : H → Set H} :
    IsMaximalStronglyMonotone ρ A ↔
      IsSetStronglyMonotone ρ A ∧
        ∀ x u : H, (∀ ⦃y v : H⦄, v ∈ A y → ρ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) → u ∈ A x :=
  Iff.rfl
/-- Every maximally $\rho$-strongly monotone operator is $\rho$-strongly monotone. -/
theorem IsMaximalStronglyMonotone.isSetStronglyMonotone {ρ : ℝ} {A : H → Set H}
    (hA : IsMaximalStronglyMonotone ρ A) : IsSetStronglyMonotone ρ A := hA.1
/-- Maximality criterion for $\rho$-strongly monotone operators. -/
theorem IsMaximalStronglyMonotone.mem_of_stronglyMonotone {ρ : ℝ} {A : H → Set H}
    (hA : IsMaximalStronglyMonotone ρ A) {x u : H}
    (h : ∀ ⦃y v : H⦄, v ∈ A y → ρ * ‖x - y‖ ^ 2 ≤ ⟪x - y, u - v⟫_ℝ) : u ∈ A x := hA.2 x u h
/-- Maximal $0$-strong monotonicity coincides with maximal monotonicity `IsMaximalMonotone`. -/
theorem isMaximalStronglyMonotone_zero_iff {A : H → Set H} :
    IsMaximalStronglyMonotone 0 A ↔ IsMaximalMonotone A := by
  simp only [isMaximalStronglyMonotone_iff, isMaximalMonotone_iff, isSetStronglyMonotone_iff,
    isSetMonotone_iff, zero_mul]

/-- Relational inversion duality between maximal $\rho$-comonotonicity and maximal $\rho$-strong
monotonicity. -/
theorem isMaximalComonotone_opInv_iff {ρ : ℝ} {A : H → Set H} :
    IsMaximalComonotone ρ (opInv A) ↔ IsMaximalStronglyMonotone ρ A := by
  simp only [isMaximalComonotone_iff, isMaximalStronglyMonotone_iff, isSetComonotone_opInv_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x u hrel ↦ ?_, fun h x u hrel ↦ ?_⟩ <;>
    exact h u x fun y v hv ↦ by rw [real_inner_comm]; exact hrel hv

/-- Relational inversion duality: $A^{-1}$ is maximally $\rho$-strongly monotone iff $A$ is
maximally $\rho$-comonotone. -/
theorem isMaximalStronglyMonotone_opInv_iff {ρ : ℝ} {A : H → Set H} :
    IsMaximalStronglyMonotone ρ (opInv A) ↔ IsMaximalComonotone ρ A := by
  simpa only [opInv_opInv] using (isMaximalComonotone_opInv_iff (ρ := ρ) (A := opInv A)).symm

/-- Equivalence between `IsMaximalStronglyMonotone ρ A` and having no proper $\rho$-strongly
monotone extension of $\mathrm{gra}(A)$. -/
theorem isMaximalStronglyMonotone_iff_graph_maximal {ρ : ℝ} {A : H → Set H} :
    IsMaximalStronglyMonotone ρ A ↔
      IsSetStronglyMonotone ρ A ∧
        ∀ B : H → Set H, IsSetStronglyMonotone ρ B → (∀ x, A x ⊆ B x) → B = A := by
  rw [← isMaximalComonotone_opInv_iff, isMaximalComonotone_iff_graph_maximal,
    isSetComonotone_opInv_iff]
  refine and_congr_right fun _ ↦ ⟨fun h B hB hsub ↦ ?_, fun h B hB hsub ↦ ?_⟩
  · have hinv := h (opInv B) (isSetComonotone_opInv_iff.mpr hB) fun x y hy ↦ hsub y hy
    simpa only [opInv_opInv] using congrArg opInv hinv
  · have hinv := h (opInv B) (isSetStronglyMonotone_opInv_iff.mpr hB) fun x y hy ↦ hsub y hy
    simpa only [opInv_opInv] using congrArg opInv hinv

/-- On a real Hilbert space, $A$ is maximally monotone iff for $\gamma > 0$ its resolvent
$J_{\gamma A}$ is firmly nonexpansive with full single-valued domain
(`setResolvent A γ = ofFun (resolvent A γ)`). -/
theorem isFirmlyNonexpansive_resolvent_iff_isMaximalMonotone [CompleteSpace H]
    {A : H → Set H} {γ : ℝ} (hγ : 0 < γ) :
    IsFirmlyNonexpansive (resolvent A γ) ∧ setResolvent A γ = ofFun (resolvent A γ) ↔
      IsMaximalMonotone A := by
  refine ⟨fun ⟨hF, hset⟩ ↦ ?_, fun hA ↦
    ⟨hA.isFirmlyNonexpansive_resolvent hγ, hA.setResolvent_eq_ofFun_resolvent hγ⟩⟩
  let B : H → Set H := opSmul γ⁻¹ (opAdd (opInv (ofFun (resolvent A γ))) (ofFun (-id)))
  have hB : IsMaximalMonotone B := isMaximalMonotone_opSmul_inv_opInv_ofFun_sub_id hF hγ
  have hresB : resolvent B γ = resolvent A γ :=
    resolvent_opSmul_inv_opInv_ofFun_sub_id (resolvent A γ) hγ.ne'
  have hsetB : setResolvent B γ = setResolvent A γ := by
    rw [hB.setResolvent_eq_ofFun_resolvent hγ, hresB, hset]
  rwa [eq_of_setResolvent_eq hγ.ne' hsetB] at hB

/-- Unit-step specialization of `isFirmlyNonexpansive_resolvent_iff_isMaximalMonotone`. -/
theorem isFirmlyNonexpansive_resolvent_one_iff_isMaximalMonotone [CompleteSpace H]
    {A : H → Set H} :
    IsFirmlyNonexpansive (resolvent A 1) ∧ setResolvent A 1 = ofFun (resolvent A 1) ↔
      IsMaximalMonotone A :=
  isFirmlyNonexpansive_resolvent_iff_isMaximalMonotone zero_lt_one

/-- Existential form of the resolvent maximal-monotonicity equivalence on a real Hilbert space. -/
theorem exists_isFirmlyNonexpansive_setResolvent_iff_isMaximalMonotone [CompleteSpace H]
    {A : H → Set H} {γ : ℝ} (hγ : 0 < γ) :
    (∃ T : H → H, IsFirmlyNonexpansive T ∧ setResolvent A γ = ofFun T) ↔ IsMaximalMonotone A := by
  refine ⟨fun ⟨T, hT, hset⟩ ↦ ?_, fun hA ↦
    ⟨resolvent A γ, (isFirmlyNonexpansive_resolvent_iff_isMaximalMonotone hγ).mpr hA⟩⟩
  let B : H → Set H := opSmul γ⁻¹ (opAdd (opInv (ofFun T)) (ofFun (-id)))
  have hB : IsMaximalMonotone B := isMaximalMonotone_opSmul_inv_opInv_ofFun_sub_id hT hγ
  have hresB : resolvent B γ = T := resolvent_opSmul_inv_opInv_ofFun_sub_id T hγ.ne'
  have hsetB : setResolvent B γ = setResolvent A γ := by
    rw [hB.setResolvent_eq_ofFun_resolvent hγ, hresB, hset]
  rwa [eq_of_setResolvent_eq hγ.ne' hsetB] at hB

end Comonotonicity

/-! ### Residual Map `H = I - γ F` and Lemma A.1 -/

section IdSubSmulDef

/-- The scaled forward displacement map $z \mapsto z - \gamma F(z)$ ($H = \mathrm{id} - \gamma F$).
-/
def idSubSmul {H : Type*} [AddCommGroup H] [SMul ℝ H] (F : H → H) (γ : ℝ) (z : H) : H :=
  z - γ • F z
theorem idSubSmul_def {H : Type*} [AddCommGroup H] [SMul ℝ H] (F : H → H) (γ : ℝ) :
    idSubSmul F γ = fun z ↦ z - γ • F z := rfl
@[simp, grind =]
theorem idSubSmul_apply {H : Type*} [AddCommGroup H] [SMul ℝ H] (F : H → H) (γ : ℝ) (z : H) :
    idSubSmul F γ z = z - γ • F z := rfl
/-- At step size `1`, `idSubSmul F 1 z = z - F z`. -/
theorem idSubSmul_one {H : Type*} [AddCommGroup H] [Module ℝ H] (F : H → H) (z : H) :
    idSubSmul F 1 z = z - F z := by
  rw [idSubSmul_apply, one_smul]

end IdSubSmulDef

section LemmaH

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem one_add_mul_inner_sub_norm_sub_sq (r : ℝ) (u w : H) :
    (1 + r) * ⟪u - w, u⟫_ℝ - ‖u - w‖ ^ 2 = r * ‖u‖ ^ 2 + (1 - r) * ⟪w, u⟫_ℝ - ‖w‖ ^ 2 := by
  have hsq : ‖u - w‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real u w
  rw [hsq, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm u w]; ring

/-- Pointwise two-point $(1 + \nu)^{-1}$-cocoercivity inequality for $I - \gamma F$ when
$\|\gamma (F(x) - F(y))\| \le \nu \|x - y\|$ with $\nu \in [0, 1]$. -/
theorem inv_one_add_mul_norm_sub_sq_le_inner_of_norm_sub_le {F : H → H} {γ ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) {x y : H} (h : ‖γ • (F x - F y)‖ ≤ ν * ‖x - y‖) :
    (1 / (1 + ν)) * ‖(x - γ • F x) - (y - γ • F y)‖ ^ 2 ≤
      ⟪(x - γ • F x) - (y - γ • F y), x - y⟫_ℝ := by
  let u : H := x - y; let w : H := γ • (F x - F y)
  have hdiff : (x - γ • F x) - (y - γ • F y) = u - w := by dsimp only [u, w]; rw [smul_sub]; abel
  have hden : 0 < 1 + ν := by linarith
  have hcs : -(‖w‖ * ‖u‖) ≤ ⟪w, u⟫_ℝ := by
    have hneg := real_inner_le_norm (-w) u; rw [inner_neg_left, norm_neg] at hneg; linarith
  have hid := one_add_mul_inner_sub_norm_sub_sq ν u w
  have hlin : (1 - ν) * (-(‖w‖ * ‖u‖)) ≤ (1 - ν) * ⟪w, u⟫_ℝ :=
    mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hν₁)
  have hprod : 0 ≤ (‖u‖ + ‖w‖) * (ν * ‖u‖ - ‖w‖) :=
    mul_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg w)) (sub_nonneg.mpr h)
  have hnonneg : 0 ≤ (1 + ν) * ⟪u - w, u⟫_ℝ - ‖u - w‖ ^ 2 := by nlinarith [hid, hlin, hprod]
  rw [hdiff, one_div, inv_mul_le_iff₀ hden]; linarith

/-- Pointwise two-point $(1/2)$-cocoercivity inequality for $I - \gamma F$ when
$\|\gamma (F(x) - F(y))\| \le \|x - y\|$. -/
theorem half_mul_norm_sub_sq_le_inner_of_norm_sub_le {F : H → H} {γ : ℝ} {x y : H}
    (h : ‖γ • (F x - F y)‖ ≤ ‖x - y‖) :
    (1 / 2 : ℝ) * ‖(x - γ • F x) - (y - γ • F y)‖ ^ 2 ≤
      ⟪(x - γ • F x) - (y - γ • F y), x - y⟫_ℝ := by
  have h1 := inv_one_add_mul_norm_sub_sq_le_inner_of_norm_sub_le
    (F := F) (γ := γ) (ν := 1) zero_le_one le_rfl (by simpa only [one_mul] using h)
  norm_num at h1; exact h1

/-- **Lemma A.1, Part 1**: on any real inner product space, $F : H \to H$
is $1$-Lipschitz iff $I - F$ is $(1/2)$-cocoercive. -/
theorem lipschitzWith_one_iff_isCocoercive_half {F : H → H} :
    LipschitzWith 1 F ↔ IsCocoercive (1 / 2) (fun x ↦ x - F x) := by
  rw [lipschitzWith_iff_dist_le_mul, isCocoercive_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hdiff : (x - F x) - (y - F y) = (x - y) - (F x - F y) := by abel
  have hid := one_add_mul_inner_sub_norm_sub_sq 1 (x - y) (F x - F y)
  have hid2 : 2 * ⟪(x - F x) - (y - F y), x - y⟫_ℝ - ‖(x - F x) - (y - F y)‖ ^ 2 =
      ‖x - y‖ ^ 2 - ‖F x - F y‖ ^ 2 := by rw [hdiff]; linarith [hid]
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  constructor
  · intro hle
    have hsq : ‖F x - F y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith
  · intro hcoc
    have hsq : ‖F x - F y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- Scaled $(1 + \gamma L)^{-1}$-cocoercivity of $I - \gamma F$ for $L$-Lipschitz $F$ with
$\gamma \ge 0$ and $\gamma L \le 1$. -/
theorem isCocoercive_inv_one_add_id_sub_smul {F : H → H} {L : ℝ≥0}
    (hF : LipschitzWith L F) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγL : γ * (L : ℝ) ≤ 1) :
    IsCocoercive (1 / (1 + γ * L)) (fun x ↦ x - γ • F x) := fun x y ↦ by
  refine inv_one_add_mul_norm_sub_sq_le_inner_of_norm_sub_le (mul_nonneg hγ₀ L.coe_nonneg) hγL ?_
  rw [norm_smul, Real.norm_of_nonneg hγ₀, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hF.dist_le_mul x y) hγ₀

/-- **Lemma A.1, Part 1 (scaled form)**: if $F$ is $L$-Lipschitz, $\gamma \ge 0$, and
$\gamma L \le 1$, then $I - \gamma F$ is $(1/2)$-cocoercive. -/
theorem isCocoercive_id_sub_smul_of_lipschitzWith {F : H → H} {L : ℝ≥0}
    (hF : LipschitzWith L F) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγL : γ * (L : ℝ) ≤ 1) :
    IsCocoercive (1 / 2) (fun x ↦ x - γ • F x) := fun x y ↦ by
  have h1 := isCocoercive_inv_one_add_id_sub_smul hF hγ₀ hγL x y
  have hpos : 0 < 1 + γ * (L : ℝ) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hγ₀ L.coe_nonneg)
  have hle : (1 / 2 : ℝ) ≤ 1 / (1 + γ * L) := by
    rw [one_div_le_one_div (by positivity) hpos]; linarith
  exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans h1

/-- Pointwise two-point strong monotonicity inequality for $I - \gamma F$. -/
theorem one_sub_mul_norm_sub_sq_le_inner_of_norm_sub_le {F : H → H} {γ ν : ℝ}
    (hγ : 0 ≤ γ) {x y : H} (h : γ * ‖F x - F y‖ ≤ ν * ‖x - y‖) :
    (1 - ν) * ‖x - y‖ ^ 2 ≤ ⟪(x - γ • F x) - (y - γ • F y), x - y⟫_ℝ := by
  have hdiff : (x - γ • F x) - (y - γ • F y) = (x - y) - γ • (F x - F y) := by
    rw [smul_sub]; abel
  have hcs : γ * ⟪F x - F y, x - y⟫_ℝ ≤ ν * ‖x - y‖ ^ 2 := by
    calc γ * ⟪F x - F y, x - y⟫_ℝ
        ≤ γ * (‖F x - F y‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hγ
      _ = (γ * ‖F x - F y‖) * ‖x - y‖ := by ring
      _ ≤ (ν * ‖x - y‖) * ‖x - y‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = ν * ‖x - y‖ ^ 2 := by ring
  rw [hdiff, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left]; linarith

/-- Pointwise two-point lower norm bound for $I - \gamma F$. -/
theorem one_sub_mul_norm_sub_le_of_norm_sub_le {F : H → H} {γ ν : ℝ}
    (hγ : 0 ≤ γ) {x y : H} (h : γ * ‖F x - F y‖ ≤ ν * ‖x - y‖) :
    (1 - ν) * ‖x - y‖ ≤ ‖(x - γ • F x) - (y - γ • F y)‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    have hsq := (one_sub_mul_norm_sub_sq_le_inner_of_norm_sub_le hγ h).trans
      (real_inner_le_norm _ _)
    exact le_of_mul_le_mul_right (by linarith) hpos

/-- **Lemma A.1, Part 2**: if $F : H \to H$ is $L$-Lipschitz and
$\eta \ge 0$, then $I - \eta F$ is $(1 - \eta L)$-strongly monotone. -/
theorem isStronglyMonotoneOperator_id_sub_smul {F : H → H} {L : ℝ≥0}
    (hF : LipschitzWith L F) {η : ℝ} (hη₀ : 0 ≤ η) :
    IsStronglyMonotoneOperator (1 - η * L) (fun x ↦ x - η • F x) := fun x y ↦
  one_sub_mul_norm_sub_sq_le_inner_of_norm_sub_le hη₀ <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hF.dist_le_mul x y) hη₀

/-- **Lemma A.1, Part 2 (norm lower bound)**: if $F$ is $L$-Lipschitz and $\eta \ge 0$, then
$(1 - \eta L) \|x - y\| \le \|(x - \eta F(x)) - (y - \eta F(y))\|$. -/
theorem one_sub_mul_norm_sub_le_norm_id_sub_smul {F : H → H} {L : ℝ≥0}
    (hF : LipschitzWith L F) {η : ℝ} (hη₀ : 0 ≤ η) (x y : H) :
    (1 - η * L) * ‖x - y‖ ≤ ‖(x - η • F x) - (y - η • F y)‖ :=
  (isStronglyMonotoneOperator_id_sub_smul hF hη₀).mul_norm_sub_le x y

end LemmaH

/-! ### Structured Inclusions, Weak MVI, and Forward-Backward Step (Section 2) -/

section StructuredOp

/-- The structured operator $T = A + F$ associated with $A : H \to \mathcal{P}(H)$ and
$F : H \to H$. -/
def structuredOp {H : Type*} [Add H] (A : H → Set H) (F : H → H) : H → Set H := opAdd A (ofFun F)
theorem structuredOp_def {H : Type*} [Add H] (A : H → Set H) (F : H → H) :
    structuredOp A F = opAdd A (ofFun F) := rfl
@[simp, grind =]
theorem mem_structuredOp_iff {H : Type*} [Add H] {A : H → Set H} {F : H → H} {z w : H} :
    w ∈ structuredOp A F z ↔ ∃ u ∈ A z, u + F z = w := by
  simp only [structuredOp_def, mem_opAdd_iff, mem_ofFun_iff]
  exact ⟨fun ⟨u, hu, _, rfl, heq⟩ ↦ ⟨u, hu, heq⟩, fun ⟨u, hu, heq⟩ ↦ ⟨u, hu, F z, rfl, heq⟩⟩
/-- Difference membership characterization for `structuredOp`. -/
theorem mem_structuredOp_iff_sub {H : Type*} [AddCommGroup H] {A : H → Set H} {F : H → H}
    {z w : H} : w ∈ structuredOp A F z ↔ w - F z ∈ A z := by
  rw [mem_structuredOp_iff]
  exact ⟨fun ⟨u, hu, heq⟩ ↦ by rw [← heq, add_sub_cancel_right]; exact hu,
    fun h ↦ ⟨w - F z, h, sub_add_cancel w (F z)⟩⟩
/-- Zero-set membership characterization: $z \in \mathrm{zer}(A + F) \iff -F(z) \in A(z)$. -/
theorem mem_zeroSet_structuredOp_iff {H : Type*} [AddCommGroup H] {A : H → Set H} {F : H → H}
    {z : H} : z ∈ zeroSet (structuredOp A F) ↔ -F z ∈ A z := by
  rw [mem_zeroSet_iff, mem_structuredOp_iff_sub, zero_sub]

end StructuredOp

section WeakMVI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pointwise Weak Minty Variational Inequality at an anchor
$z^\star \in H$: $\rho \|v\|^2 \le \langle v, z - z^\star \rangle$ for every $(z, v) \in
\mathrm{gra}(T)$. -/
def SatisfiesWeakMVIAt (T : H → Set H) (ρ : ℝ) (zStar : H) : Prop :=
  ∀ ⦃z v : H⦄, v ∈ T z → ρ * ‖v‖ ^ 2 ≤ ⟪v, z - zStar⟫_ℝ
theorem satisfiesWeakMVIAt_def (T : H → Set H) (ρ : ℝ) (zStar : H) :
    SatisfiesWeakMVIAt T ρ zStar ↔
      ∀ ⦃z v : H⦄, v ∈ T z → ρ * ‖v‖ ^ 2 ≤ ⟪v, z - zStar⟫_ℝ := Iff.rfl
@[simp, grind =]
theorem satisfiesWeakMVIAt_iff {T : H → Set H} {ρ : ℝ} {zStar : H} :
    SatisfiesWeakMVIAt T ρ zStar ↔
      ∀ ⦃z v : H⦄, v ∈ T z → ρ * ‖v‖ ^ 2 ≤ ⟪v, z - zStar⟫_ℝ := Iff.rfl
/-- Decreasing $\rho$ preserves `SatisfiesWeakMVIAt`. -/
theorem SatisfiesWeakMVIAt.mono_rho {T : H → Set H} {ρ₁ ρ₂ : ℝ} {zStar : H}
    (h : SatisfiesWeakMVIAt T ρ₂ zStar) (hρ : ρ₁ ≤ ρ₂) : SatisfiesWeakMVIAt T ρ₁ zStar :=
  fun _ _ hv ↦ (mul_le_mul_of_nonneg_right hρ (sq_nonneg _)).trans (h hv)

/-- Set-level Weak Minty Variational Inequality: $\mathcal{S}^\star$
is nonempty, contained in $\mathrm{zer}(T)$, and `SatisfiesWeakMVIAt T ρ zStar` holds for every
$z^\star \in \mathcal{S}^\star$. -/
def SatisfiesWeakMVI (T : H → Set H) (SStar : Set H) (ρ : ℝ) : Prop :=
  SStar.Nonempty ∧ SStar ⊆ zeroSet T ∧ ∀ zStar ∈ SStar, SatisfiesWeakMVIAt T ρ zStar
theorem satisfiesWeakMVI_def (T : H → Set H) (SStar : Set H) (ρ : ℝ) :
    SatisfiesWeakMVI T SStar ρ ↔
      SStar.Nonempty ∧ SStar ⊆ zeroSet T ∧ ∀ zStar ∈ SStar, SatisfiesWeakMVIAt T ρ zStar :=
  Iff.rfl
@[grind =]
theorem satisfiesWeakMVI_iff {T : H → Set H} {SStar : Set H} {ρ : ℝ} :
    SatisfiesWeakMVI T SStar ρ ↔
      SStar.Nonempty ∧ SStar ⊆ zeroSet T ∧ ∀ zStar ∈ SStar, SatisfiesWeakMVIAt T ρ zStar :=
  Iff.rfl
/-- Nonemptiness of the anchor set $\mathcal{S}^\star$ under `SatisfiesWeakMVI`. -/
theorem SatisfiesWeakMVI.nonempty {T : H → Set H} {SStar : Set H} {ρ : ℝ}
    (h : SatisfiesWeakMVI T SStar ρ) : SStar.Nonempty := h.1
/-- Every anchor in $\mathcal{S}^\star$ is a zero of $T$ under `SatisfiesWeakMVI`. -/
theorem SatisfiesWeakMVI.subset_zeroSet {T : H → Set H} {SStar : Set H} {ρ : ℝ}
    (h : SatisfiesWeakMVI T SStar ρ) : SStar ⊆ zeroSet T := h.2.1
/-- Pointwise Weak MVI inequality at any $z^\star \in \mathcal{S}^\star$. -/
theorem SatisfiesWeakMVI.at {T : H → Set H} {SStar : Set H} {ρ : ℝ}
    (h : SatisfiesWeakMVI T SStar ρ) {zStar : H} (hz : zStar ∈ SStar) :
    SatisfiesWeakMVIAt T ρ zStar := h.2.2 zStar hz
/-- Decreasing $\rho$ preserves `SatisfiesWeakMVI`. -/
theorem SatisfiesWeakMVI.mono_rho {T : H → Set H} {SStar : Set H} {ρ₁ ρ₂ : ℝ}
    (h : SatisfiesWeakMVI T SStar ρ₂) (hρ : ρ₁ ≤ ρ₂) : SatisfiesWeakMVI T SStar ρ₁ :=
  ⟨h.nonempty, h.subset_zeroSet, fun _ hz ↦ (h.at hz).mono_rho hρ⟩
/-- Passing to a nonempty subset $\mathcal{S}' \subseteq \mathcal{S}^\star$ preserves
`SatisfiesWeakMVI`. -/
theorem SatisfiesWeakMVI.mono_set {T : H → Set H} {S₁ S₂ : Set H} {ρ : ℝ}
    (h : SatisfiesWeakMVI T S₂ ρ) (hsub : S₁ ⊆ S₂) (hne : S₁.Nonempty) :
    SatisfiesWeakMVI T S₁ ρ :=
  ⟨hne, hsub.trans h.subset_zeroSet, fun _ hz ↦ h.at (hsub hz)⟩
/-- Domain-restricted Weak Minty Variational Inequality on $D \subseteq H$. -/
def SatisfiesWeakMVIOn (T : H → Set H) (D SStar : Set H) (ρ : ℝ) : Prop :=
  SStar.Nonempty ∧ SStar ⊆ zeroSet T ∧
    ∀ zStar ∈ SStar, ∀ ⦃z v : H⦄, z ∈ D → v ∈ T z → ρ * ‖v‖ ^ 2 ≤ ⟪v, z - zStar⟫_ℝ
theorem satisfiesWeakMVIOn_def (T : H → Set H) (D SStar : Set H) (ρ : ℝ) :
    SatisfiesWeakMVIOn T D SStar ρ ↔
      SStar.Nonempty ∧ SStar ⊆ zeroSet T ∧
        ∀ zStar ∈ SStar, ∀ ⦃z v : H⦄, z ∈ D → v ∈ T z → ρ * ‖v‖ ^ 2 ≤ ⟪v, z - zStar⟫_ℝ :=
  Iff.rfl
@[simp, grind =]
theorem satisfiesWeakMVIOn_iff {T : H → Set H} {D SStar : Set H} {ρ : ℝ} :
    SatisfiesWeakMVIOn T D SStar ρ ↔
      SStar.Nonempty ∧ SStar ⊆ zeroSet T ∧
        ∀ zStar ∈ SStar, ∀ ⦃z v : H⦄, z ∈ D → v ∈ T z → ρ * ‖v‖ ^ 2 ≤ ⟪v, z - zStar⟫_ℝ :=
  Iff.rfl
/-- `SatisfiesWeakMVIOn` on `Set.univ` coincides with `SatisfiesWeakMVI`. -/
theorem satisfiesWeakMVIOn_univ_iff {T : H → Set H} {SStar : Set H} {ρ : ℝ} :
    SatisfiesWeakMVIOn T Set.univ SStar ρ ↔ SatisfiesWeakMVI T SStar ρ := by
  simp only [satisfiesWeakMVIOn_iff, satisfiesWeakMVI_iff, satisfiesWeakMVIAt_iff, Set.mem_univ,
    forall_const]
/-- Decreasing $\rho$ preserves `SatisfiesWeakMVIOn`. -/
theorem SatisfiesWeakMVIOn.mono_rho {T : H → Set H} {D SStar : Set H} {ρ₁ ρ₂ : ℝ}
    (h : SatisfiesWeakMVIOn T D SStar ρ₂) (hρ : ρ₁ ≤ ρ₂) : SatisfiesWeakMVIOn T D SStar ρ₁ :=
  ⟨h.1, h.2.1, fun zStar hz _ _ hzd hv ↦
    (mul_le_mul_of_nonneg_right hρ (sq_nonneg _)).trans (h.2.2 zStar hz hzd hv)⟩
/-- Restricting the domain $D_1 \subseteq D_2$ preserves `SatisfiesWeakMVIOn`. -/
theorem SatisfiesWeakMVIOn.mono {T : H → Set H} {D₁ D₂ SStar : Set H} {ρ : ℝ}
    (h : SatisfiesWeakMVIOn T D₂ SStar ρ) (hsub : D₁ ⊆ D₂) :
    SatisfiesWeakMVIOn T D₁ SStar ρ :=
  ⟨h.1, h.2.1, fun zStar hz _ _ hzd hv ↦ h.2.2 zStar hz (hsub hzd) hv⟩
/-- Global `SatisfiesWeakMVI` implies `SatisfiesWeakMVIOn` on any subset $D \subseteq H$. -/
theorem SatisfiesWeakMVI.satisfiesWeakMVIOn {T : H → Set H} {SStar : Set H} {ρ : ℝ}
    (h : SatisfiesWeakMVI T SStar ρ) (D : Set H) : SatisfiesWeakMVIOn T D SStar ρ :=
  (satisfiesWeakMVIOn_univ_iff.mpr h).mono (Set.subset_univ D)
/-- Every $\rho$-comonotone operator with nonempty zero set satisfies the Weak MVI across its full
zero set with parameter $\rho$. -/
theorem IsSetComonotone.satisfiesWeakMVI {ρ : ℝ} {T : H → Set H}
    (hT : IsSetComonotone ρ T) (hne : (zeroSet T).Nonempty) :
    SatisfiesWeakMVI T (zeroSet T) ρ := by
  refine ⟨hne, Subset.rfl, fun zStar hz z v hv ↦ ?_⟩
  rw [mem_zeroSet_iff] at hz; simpa only [sub_zero, real_inner_comm] using hT hv hz
/-- Every monotone operator with nonempty zero set satisfies the Minty variational inequality
(`ρ = 0`) across its full zero set. -/
theorem IsSetMonotone.satisfiesWeakMVI {T : H → Set H} (hT : IsSetMonotone T)
    (hne : (zeroSet T).Nonempty) : SatisfiesWeakMVI T (zeroSet T) 0 :=
  (isSetComonotone_zero_iff.mpr hT).satisfiesWeakMVI hne
end WeakMVI

section ForwardBackward

section Algebraic

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Forward-backward operator $G_\gamma(z) = (\mathrm{id} + \gamma A)^{-1}(z - \gamma F(z))$. -/
noncomputable def fbOp (A : H → Set H) (F : H → H) (γ : ℝ) (z : H) : H :=
  resolvent A γ (z - γ • F z)
theorem fbOp_def (A : H → Set H) (F : H → H) (γ : ℝ) :
    fbOp A F γ = fun z ↦ resolvent A γ (z - γ • F z) := rfl
@[simp, grind =]
theorem fbOp_apply (A : H → Set H) (F : H → H) (γ : ℝ) (z : H) :
    fbOp A F γ z = resolvent A γ (z - γ • F z) := rfl
/-- Expression of `fbOp` via `idSubSmul`. -/
theorem fbOp_eq_resolvent_idSubSmul (A : H → Set H) (F : H → H) (γ : ℝ) (z : H) :
    fbOp A F γ z = resolvent A γ (idSubSmul F γ z) := rfl

end Algebraic

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Resolvent inclusion for `fbOp`: $\gamma^{-1}((z - \gamma F(z)) - G_\gamma(z)) \in
A(G_\gamma(z))$. -/
theorem sub_fbOp_mem {A : H → Set H} (hA : IsMaximalMonotone A) (F : H → H)
    {γ : ℝ} (hγ : 0 < γ) (z : H) :
    γ⁻¹ • ((z - γ • F z) - fbOp A F γ z) ∈ A (fbOp A F γ z) :=
  hA.sub_resolvent_mem hγ (z - γ • F z)

/-- **Structured inclusion certificate**: for maximally monotone $A$,
$\gamma > 0$, and $H = \mathrm{id} - \gamma F$,
$\gamma^{-1}(H(z) - H(G_\gamma(z))) \in (A + F)(G_\gamma(z))$. -/
theorem mem_structuredOp_fbOp {A : H → Set H} (hA : IsMaximalMonotone A) (F : H → H)
    {γ : ℝ} (hγ : 0 < γ) (z : H) :
    γ⁻¹ • (idSubSmul F γ z - idSubSmul F γ (fbOp A F γ z)) ∈
      structuredOp A F (fbOp A F γ z) := by
  rw [mem_structuredOp_iff]
  refine ⟨γ⁻¹ • ((z - γ • F z) - fbOp A F γ z), sub_fbOp_mem hA F hγ z, ?_⟩
  simp only [idSubSmul_apply]
  have hrew : (z - γ • F z) - (fbOp A F γ z - γ • F (fbOp A F γ z)) =
      ((z - γ • F z) - fbOp A F γ z) + γ • F (fbOp A F γ z) := by abel
  rw [hrew, smul_add, inv_smul_smul₀ hγ.ne']

/-- Fixed-point characterization of `fbOp`: for maximally monotone $A$ and $\gamma > 0$,
$G_\gamma(z) = z \iff z \in \mathrm{zer}(A + F)$. -/
theorem fbOp_fixedPt_iff {A : H → Set H} (hA : IsMaximalMonotone A) (F : H → H)
    {γ : ℝ} (hγ : 0 < γ) {z : H} :
    fbOp A F γ z = z ↔ z ∈ zeroSet (structuredOp A F) := by
  rw [fbOp_apply, eq_comm, hA.eq_resolvent_iff_mem hγ, mem_zeroSet_structuredOp_iff]
  simp only [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hγ.ne']

/-- Every zero of $A + F$ is a fixed point of `fbOp A F γ` for $\gamma > 0$. -/
theorem fbOp_eq_self_of_mem_zeroSet {A : H → Set H} (hA : IsMaximalMonotone A) (F : H → H)
    {γ : ℝ} (hγ : 0 < γ) {z : H} (hz : z ∈ zeroSet (structuredOp A F)) :
    fbOp A F γ z = z :=
  (fbOp_fixedPt_iff hA F hγ).mpr hz

/-- The fixed-point set of `fbOp A F γ` coincides with `zeroSet (structuredOp A F)`. -/
theorem fixedPoints_fbOp {A : H → Set H} (hA : IsMaximalMonotone A) (F : H → H)
    {γ : ℝ} (hγ : 0 < γ) :
    Function.fixedPoints (fbOp A F γ) = zeroSet (structuredOp A F) :=
  Set.ext fun _ ↦ fbOp_fixedPt_iff hA F hγ

/-- Lipschitz continuity of `fbOp A F γ`: `fbOp A F γ` is $(1 + \gamma L)$-Lipschitz. -/
theorem lipschitzWith_fbOp {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0}
    (hF : LipschitzWith L F) {γ : ℝ} (hγ : 0 < γ) :
    LipschitzWith (1 + Real.toNNReal γ * L) (fbOp A F γ) := by
  have hres : LipschitzWith 1 (resolvent A γ) :=
    (hA.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one
  have hid : LipschitzWith (1 + Real.toNNReal γ * L) (idSubSmul F γ) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, Real.coe_toNNReal γ hγ.le,
      dist_eq_norm, idSubSmul_apply]
    have hrew : (x - γ • F x) - (y - γ • F y) = (x - y) - γ • (F x - F y) := by
      rw [smul_sub]; abel
    have hF_norm : ‖F x - F y‖ ≤ (L : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hF.dist_le_mul x y
    rw [hrew]
    calc ‖(x - y) - γ • (F x - F y)‖
        ≤ ‖x - y‖ + ‖γ • (F x - F y)‖ := norm_sub_le _ _
      _ = ‖x - y‖ + γ * ‖F x - F y‖ := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
      _ ≤ ‖x - y‖ + γ * ((L : ℝ) * ‖x - y‖) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hF_norm hγ.le) _
      _ = (1 + γ * L) * ‖x - y‖ := by ring
  rw [fbOp_def]
  simpa only [one_mul, Function.comp_def, idSubSmul_apply] using hres.comp hid

/-- Distance bound $\|G_\gamma(z) - z^\star\| \le (1 + \gamma L) \|z - z^\star\|$ for
$z^\star \in \mathrm{zer}(A + F)$. -/
theorem norm_fbOp_sub_le {A : H → Set H} (hA : IsMaximalMonotone A) {F : H → H} {L : ℝ≥0}
    (hF : LipschitzWith L F) {γ : ℝ} (hγ : 0 < γ) {z zStar : H}
    (hz : zStar ∈ zeroSet (structuredOp A F)) :
    ‖fbOp A F γ z - zStar‖ ≤ (1 + γ * L) * ‖z - zStar‖ := by
  have hfix := fbOp_eq_self_of_mem_zeroSet hA F hγ hz
  have hlip := (lipschitzWith_fbOp hA hF hγ).dist_le_mul z zStar
  simp only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, Real.coe_toNNReal γ hγ.le,
    dist_eq_norm, hfix] at hlip
  exact hlip

/-- Specialization of `fbOp` to $A = 0$ (`ofFun 0`): `fbOp (ofFun 0) F γ z = z - γ • F z`. -/
theorem fbOp_zero (F : H → H) {γ : ℝ} (hγ : 0 < γ) (z : H) :
    fbOp (ofFun (0 : H → H)) F γ z = z - γ • F z := by
  symm; rw [fbOp_apply, isMaximalMonotone_zero.eq_resolvent_iff_mem hγ, mem_ofFun_iff]; simp

/-- Specialization of `fbOp` to a convex normal cone $A = N_C$:
`fbOp (convexNormalCone C) F γ z = Metric.nearestPointProj C (z - γ • F z)`. -/
theorem fbOp_convexNormalCone {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (F : H → H) {γ : ℝ} (hγ : 0 < γ) (z : H) :
    fbOp (VariationalAnalysis.convexNormalCone C) F γ z =
      Metric.nearestPointProj C (z - γ • F z) :=
  resolvent_convexNormalCone_eq_nearestPointProj hC_ne hC_closed hC_conv hγ (z - γ • F z)

end Hilbert

end ForwardBackward

/-! ### Common First-Order Optimality Helpers for Smooth-Plus-Convex Minimization -/

section OptimalityHelpers

private lemma exists_mem_Ioo_abs_sub_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x₀ : E} (hdiff : DifferentiableAt ℝ f x₀) (x : E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      |f (x₀ + t • (x - x₀)) - f x₀ - t * ⟪gradient f x₀, x - x₀⟫_ℝ| < t * ε := by
  have harg : HasDerivAt (fun t : ℝ ↦ x₀ + t • (x - x₀)) (x - x₀) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (x - x₀)).const_add x₀
  have hf0 : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + (0 : ℝ) • (x - x₀)) := by
    simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ f (x₀ + t • (x - x₀))) ⟪gradient f x₀, x - x₀⟫_ℝ 0 := by
    simpa only [Function.comp_def, inner_gradient_left] using
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf0 harg
  have htend := (hasDerivAt_iff_tendsto.mp hline).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, ht_err, ht0, ht1⟩ :=
    ((htend.eventually (gt_mem_nhds hε)).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  rw [zero_smul, add_zero, sub_zero, Real.norm_of_nonneg ht0.le, smul_eq_mul, Real.norm_eq_abs,
    inv_mul_lt_iff₀ ht0] at ht_err
  exact ⟨t, ⟨ht0, ht1⟩, ht_err⟩

private lemma inner_gradient_le_sub_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x₀ : E}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : DifferentiableAt ℝ f x₀) (x : E) :
    ⟪gradient f x₀, x - x₀⟫_ℝ ≤ f x - f x₀ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨t, ⟨ht0, ht1⟩, ht_err⟩ := exists_mem_Ioo_abs_sub_lt hdiff x hε
  have hcomb : (1 - t) • x₀ + t • x = x₀ + t • (x - x₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hcvx := hconv.2 (Set.mem_univ x₀) (Set.mem_univ x) (sub_nonneg.2 ht1.le) ht0.le
    (sub_add_cancel 1 t)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hcvx
  have habs := (abs_lt.mp ht_err).1
  have hmul : t * ⟪gradient f x₀, x - x₀⟫_ℝ < t * (f x - f x₀ + ε) := by linarith
  exact (lt_of_mul_lt_mul_left hmul ht0.le).le

private lemma neg_gradient_mem_subdifferential_of_isMinOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → EReal} {x₀ : E}
    (hbot : ∀ x, g x ≠ ⊥) (hx₀_top : g x₀ ≠ ⊤)
    (hconv : Convex ℝ {q : E × ℝ | g q.1 ≤ q.2}) (hdiff : DifferentiableAt ℝ f x₀)
    (hmin : ∀ x, (f x₀ : EReal) + g x₀ ≤ (f x : EReal) + g x) :
    -gradient f x₀ ∈ TauCeti.subdifferential (innerₗ E) g x₀ := by
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hbot hx₀_top).2
    fun x hx_top ↦ ?_
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm]
  suffices hinner : -⟪gradient f x₀, x - x₀⟫_ℝ ≤ (g x).toReal - (g x₀).toReal by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨t, ⟨ht0, ht1⟩, ht_err⟩ := exists_mem_Ioo_abs_sub_lt hdiff x hε
  have hcomb : (1 - t) • x₀ + t • x = x₀ + t • (x - x₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hmem₀ : (x₀, (g x₀).toReal) ∈ {q : E × ℝ | g q.1 ≤ q.2} := by
    simp [EReal.coe_toReal hx₀_top (hbot x₀)]
  have hmemx : (x, (g x).toReal) ∈ {q : E × ℝ | g q.1 ≤ q.2} := by
    simp [EReal.coe_toReal hx_top (hbot x)]
  have hgepi := hconv hmem₀ hmemx (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, hcomb] at hgepi
  have hmin_t := (hmin (x₀ + t • (x - x₀))).trans (add_le_add le_rfl hgepi)
  conv_lhs at hmin_t => rw [← EReal.coe_toReal hx₀_top (hbot x₀)]
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_t
  have hlin : f (x₀ + t • (x - x₀)) - f x₀ - t * ⟪gradient f x₀, x - x₀⟫_ℝ < t * ε :=
    (le_abs_self _).trans_lt ht_err
  have hmul : t * (-⟪gradient f x₀, x - x₀⟫_ℝ) < t * ((g x).toReal - (g x₀).toReal + ε) := by
    linarith
  exact (lt_of_mul_lt_mul_left hmul ht0.le).le

private lemma isMinOn_add_of_neg_gradient_mem_subdifferential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → EReal} {x₀ : E}
    (hconv_f : ConvexOn ℝ Set.univ f) (hdiff : DifferentiableAt ℝ f x₀)
    (hmem : -gradient f x₀ ∈ TauCeti.subdifferential (innerₗ E) g x₀) (x : E) :
    (f x₀ : EReal) + g x₀ ≤ (f x : EReal) + g x := by
  have hbot : g x₀ ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential (innerₗ E) hmem
  have htop : g x₀ ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hmem
  rcases eq_or_ne (g x) ⊤ with hgx | hgx
  · rw [hgx, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  have hbot_x : g x ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ E) hmem x
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hmem hgx
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm] at hsub
  have hf_le := inner_gradient_le_sub_of_convexOn hconv_f hdiff x
  rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hgx hbot_x,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

end OptimalityHelpers

/-! ### Example 1: Structured Minimax Optimization -/

section MinimaxExample

section MinimaxDefs

variable {H₁ H₂ : Type*}

/-- Constrained saddle-point predicate on `D₁ × D₂` for
$\min_{x \in D_1} \max_{y \in D_2} (\varphi(x, y) + g(x) - h(y))$. -/
def IsMinimaxSaddleOn (D₁ : Set H₁) (D₂ : Set H₂) (φ : H₁ → H₂ → ℝ) (g : H₁ → EReal)
    (h : H₂ → EReal) (zStar : WithLp 2 (H₁ × H₂)) : Prop :=
  (WithLp.ofLp zStar).1 ∈ D₁ ∧ (WithLp.ofLp zStar).2 ∈ D₂ ∧
    g (WithLp.ofLp zStar).1 ≠ ⊥ ∧ g (WithLp.ofLp zStar).1 ≠ ⊤ ∧
    h (WithLp.ofLp zStar).2 ≠ ⊥ ∧ h (WithLp.ofLp zStar).2 ≠ ⊤ ∧
    (∀ x ∈ D₁, (φ (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 : EReal) +
      g (WithLp.ofLp zStar).1 ≤ (φ x (WithLp.ofLp zStar).2 : EReal) + g x) ∧
    (∀ y ∈ D₂, (-φ (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 : EReal) +
      h (WithLp.ofLp zStar).2 ≤ (-φ (WithLp.ofLp zStar).1 y : EReal) + h y)
theorem isMinimaxSaddleOn_def (D₁ : Set H₁) (D₂ : Set H₂) (φ : H₁ → H₂ → ℝ) (g : H₁ → EReal)
    (h : H₂ → EReal) (zStar : WithLp 2 (H₁ × H₂)) :
    IsMinimaxSaddleOn D₁ D₂ φ g h zStar ↔
      (WithLp.ofLp zStar).1 ∈ D₁ ∧ (WithLp.ofLp zStar).2 ∈ D₂ ∧
        g (WithLp.ofLp zStar).1 ≠ ⊥ ∧ g (WithLp.ofLp zStar).1 ≠ ⊤ ∧
        h (WithLp.ofLp zStar).2 ≠ ⊥ ∧ h (WithLp.ofLp zStar).2 ≠ ⊤ ∧
        (∀ x ∈ D₁, (φ (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 : EReal) +
          g (WithLp.ofLp zStar).1 ≤ (φ x (WithLp.ofLp zStar).2 : EReal) + g x) ∧
        (∀ y ∈ D₂, (-φ (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 : EReal) +
          h (WithLp.ofLp zStar).2 ≤ (-φ (WithLp.ofLp zStar).1 y : EReal) + h y) := Iff.rfl
@[simp, grind =]
theorem isMinimaxSaddleOn_iff {D₁ : Set H₁} {D₂ : Set H₂} {φ : H₁ → H₂ → ℝ} {g : H₁ → EReal}
    {h : H₂ → EReal} {zStar : WithLp 2 (H₁ × H₂)} :
    IsMinimaxSaddleOn D₁ D₂ φ g h zStar ↔
      (WithLp.ofLp zStar).1 ∈ D₁ ∧ (WithLp.ofLp zStar).2 ∈ D₂ ∧
        g (WithLp.ofLp zStar).1 ≠ ⊥ ∧ g (WithLp.ofLp zStar).1 ≠ ⊤ ∧
        h (WithLp.ofLp zStar).2 ≠ ⊥ ∧ h (WithLp.ofLp zStar).2 ≠ ⊤ ∧
        (∀ x ∈ D₁, (φ (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 : EReal) +
          g (WithLp.ofLp zStar).1 ≤ (φ x (WithLp.ofLp zStar).2 : EReal) + g x) ∧
        (∀ y ∈ D₂, (-φ (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 : EReal) +
          h (WithLp.ofLp zStar).2 ≤ (-φ (WithLp.ofLp zStar).1 y : EReal) + h y) := Iff.rfl

/-- Global saddle-point predicate for $\min_x \max_y (\varphi(x, y) + g(x) - h(y))$. -/
def IsMinimaxSaddle (φ : H₁ → H₂ → ℝ) (g : H₁ → EReal) (h : H₂ → EReal)
    (zStar : WithLp 2 (H₁ × H₂)) : Prop :=
  IsMinimaxSaddleOn Set.univ Set.univ φ g h zStar
theorem isMinimaxSaddle_def (φ : H₁ → H₂ → ℝ) (g : H₁ → EReal) (h : H₂ → EReal)
    (zStar : WithLp 2 (H₁ × H₂)) :
    IsMinimaxSaddle φ g h zStar ↔ IsMinimaxSaddleOn Set.univ Set.univ φ g h zStar := Iff.rfl
@[grind =]
theorem isMinimaxSaddle_iff {φ : H₁ → H₂ → ℝ} {g : H₁ → EReal} {h : H₂ → EReal}
    {zStar : WithLp 2 (H₁ × H₂)} :
    IsMinimaxSaddle φ g h zStar ↔
      g (WithLp.ofLp zStar).1 ≠ ⊥ ∧ g (WithLp.ofLp zStar).1 ≠ ⊤ ∧
        h (WithLp.ofLp zStar).2 ≠ ⊥ ∧ h (WithLp.ofLp zStar).2 ≠ ⊤ ∧
        (∀ x : H₁, (φ (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 : EReal) +
          g (WithLp.ofLp zStar).1 ≤ (φ x (WithLp.ofLp zStar).2 : EReal) + g x) ∧
        (∀ y : H₂, (-φ (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 : EReal) +
          h (WithLp.ofLp zStar).2 ≤ (-φ (WithLp.ofLp zStar).1 y : EReal) + h y) := by
  simp [isMinimaxSaddle_def]
/-- `IsMinimaxSaddleOn` on `Set.univ ×ˢ Set.univ` coincides with `IsMinimaxSaddle`. -/
theorem isMinimaxSaddleOn_univ_iff {φ : H₁ → H₂ → ℝ} {g : H₁ → EReal} {h : H₂ → EReal}
    {zStar : WithLp 2 (H₁ × H₂)} :
    IsMinimaxSaddleOn Set.univ Set.univ φ g h zStar ↔ IsMinimaxSaddle φ g h zStar := Iff.rfl

/-- Real-valued saddle-point inequality $\mathcal{L}(x^\star, y) \le \mathcal{L}(x^\star, y^\star)
\le \mathcal{L}(x, y^\star)$ at points $(x, y)$ where $g(x)$ and $h(y)$ are finite. -/
theorem IsMinimaxSaddle.saddle_ineq {φ : H₁ → H₂ → ℝ} {g : H₁ → EReal} {h : H₂ → EReal}
    {zStar : WithLp 2 (H₁ × H₂)} (hsad : IsMinimaxSaddle φ g h zStar)
    {x : H₁} (hx_bot : g x ≠ ⊥) (hx_top : g x ≠ ⊤)
    {y : H₂} (hy_bot : h y ≠ ⊥) (hy_top : h y ≠ ⊤) :
    φ (WithLp.ofLp zStar).1 y + (g (WithLp.ofLp zStar).1).toReal - (h y).toReal ≤
      φ (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 +
        (g (WithLp.ofLp zStar).1).toReal - (h (WithLp.ofLp zStar).2).toReal ∧
    φ (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2 +
        (g (WithLp.ofLp zStar).1).toReal - (h (WithLp.ofLp zStar).2).toReal ≤
      φ x (WithLp.ofLp zStar).2 + (g x).toReal - (h (WithLp.ofLp zStar).2).toReal := by
  rw [isMinimaxSaddle_iff] at hsad
  rcases hsad with ⟨hg_bot, hg_top, hh_bot, hh_top, hmin, hmax⟩
  have h1 := hmax y; have h2 := hmin x
  rw [← EReal.coe_toReal hh_top hh_bot, ← EReal.coe_toReal hy_top hy_bot,
    ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at h1
  rw [← EReal.coe_toReal hg_top hg_bot, ← EReal.coe_toReal hx_top hx_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  exact ⟨by linarith, by linarith⟩

end MinimaxDefs

section MinimaxOperators

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- Block subdifferential operator $A(x, y) = \partial g(x) \times \partial h(y)$ on
`WithLp 2 (H₁ × H₂)`. -/
def minimaxMonotoneOp (g : H₁ → EReal) (h : H₂ → EReal) (z : WithLp 2 (H₁ × H₂)) :
    Set (WithLp 2 (H₁ × H₂)) :=
  {v | (WithLp.ofLp v).1 ∈ TauCeti.subdifferential (innerₗ H₁) g (WithLp.ofLp z).1 ∧
    (WithLp.ofLp v).2 ∈ TauCeti.subdifferential (innerₗ H₂) h (WithLp.ofLp z).2}
theorem minimaxMonotoneOp_def (g : H₁ → EReal) (h : H₂ → EReal) (z : WithLp 2 (H₁ × H₂)) :
    minimaxMonotoneOp g h z =
      {v | (WithLp.ofLp v).1 ∈ TauCeti.subdifferential (innerₗ H₁) g (WithLp.ofLp z).1 ∧
        (WithLp.ofLp v).2 ∈ TauCeti.subdifferential (innerₗ H₂) h (WithLp.ofLp z).2} := rfl
@[simp, grind =]
theorem mem_minimaxMonotoneOp_iff {g : H₁ → EReal} {h : H₂ → EReal}
    {z v : WithLp 2 (H₁ × H₂)} :
    v ∈ minimaxMonotoneOp g h z ↔
      (WithLp.ofLp v).1 ∈ TauCeti.subdifferential (innerₗ H₁) g (WithLp.ofLp z).1 ∧
      (WithLp.ofLp v).2 ∈ TauCeti.subdifferential (innerₗ H₂) h (WithLp.ofLp z).2 := Iff.rfl

/-- Constrained minimax specialization via extended-real indicators and convex normal cones. -/
theorem mem_minimaxMonotoneOp_indicatorEReal_iff (C₁ : Set H₁) (C₂ : Set H₂)
    (z v : WithLp 2 (H₁ × H₂)) :
    v ∈ minimaxMonotoneOp (indicatorEReal C₁) (indicatorEReal C₂) z ↔
      (WithLp.ofLp v).1 ∈ VariationalAnalysis.convexNormalCone C₁ (WithLp.ofLp z).1 ∧
      (WithLp.ofLp v).2 ∈ VariationalAnalysis.convexNormalCone C₂ (WithLp.ofLp z).2 := by
  simp only [mem_minimaxMonotoneOp_iff, subdifferential_indicatorEReal_eq_convexNormalCone]

end MinimaxOperators

section MinimaxHilbert

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

private lemma exists_nonpos_sub_of_isMaximalMonotone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {A : E → Set E} (hA : IsMaximalMonotone A) (x u : E) :
    ∃ p : E × E, p.2 ∈ A p.1 ∧ ⟪x - p.1, u - p.2⟫_ℝ ≤ 0 ∧
      (u ∉ A x → ⟪x - p.1, u - p.2⟫_ℝ < 0) := by
  classical
  by_cases hmem : u ∈ A x
  · exact ⟨(x, u), hmem, by simp, fun h ↦ False.elim (h hmem)⟩
  · have hfail : ¬ ∀ ⦃y v : E⦄, v ∈ A y → 0 ≤ ⟪x - y, u - v⟫_ℝ :=
      fun hmono ↦ hmem (hA.mem_of_monotone hmono)
    push Not at hfail; obtain ⟨y, v, hv, hlt⟩ := hfail
    exact ⟨(y, v), hv, hlt.le, fun _ ↦ hlt⟩

/-- Maximal monotonicity of $A(x, y) = (\partial g(x), \partial h(y))$ on `WithLp 2 (H₁ × H₂)`
whenever $g$ and $h$ are proper, epigraph-convex, and lower semicontinuous. -/
theorem isMaximalMonotone_minimaxMonotoneOp {g : H₁ → EReal} {h : H₂ → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2}) (hh_lsc : LowerSemicontinuous h) :
    IsMaximalMonotone (minimaxMonotoneOp g h) := by
  have hA₁ := isMaximalMonotone_subdifferential hg_prop hg_conv hg_lsc
  have hA₂ := isMaximalMonotone_subdifferential hh_prop hh_conv hh_lsc
  refine ⟨fun x y u v hu hv ↦ ?_, fun x u hrel ↦ ?_⟩
  · rw [WithLp.prod_inner_apply]
    exact add_nonneg (hA₁.isSetMonotone hu.1 hv.1) (hA₂.isSetMonotone hu.2 hv.2)
  · obtain ⟨⟨y₂, v₂⟩, hv₂, hle₂, _⟩ :=
      exists_nonpos_sub_of_isMaximalMonotone hA₂ (WithLp.ofLp x).2 (WithLp.ofLp u).2
    obtain ⟨⟨y₁, v₁⟩, hv₁, hle₁, _⟩ :=
      exists_nonpos_sub_of_isMaximalMonotone hA₁ (WithLp.ofLp x).1 (WithLp.ofLp u).1
    refine ⟨hA₁.mem_of_monotone fun y₁' v₁' hv₁' ↦ ?_,
        hA₂.mem_of_monotone fun y₂' v₂' hv₂' ↦ ?_⟩
    · have htest := hrel (y := WithLp.toLp 2 (y₁', y₂)) (v := WithLp.toLp 2 (v₁', v₂))
        ⟨hv₁', hv₂⟩
      simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at htest
      linarith
    · have htest := hrel (y := WithLp.toLp 2 (y₁, y₂')) (v := WithLp.toLp 2 (v₁, v₂'))
        ⟨hv₁, hv₂'⟩
      simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] at htest
      linarith

/-- Proximal resolvent formula (`Setup.tex`):
$J_{\gamma A}(x, y) = (\mathrm{prox}_{\gamma g}(x), \mathrm{prox}_{\gamma h}(y))$. -/
theorem resolvent_minimaxMonotoneOp_eq {g : H₁ → EReal} {h : H₂ → EReal}
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (hh_prop : VariationalAnalysis.IsProperPotential h)
    (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2}) (hh_lsc : LowerSemicontinuous h)
    {γ : ℝ} (hγ : 0 < γ) (z : WithLp 2 (H₁ × H₂)) :
    resolvent (minimaxMonotoneOp g h) γ z =
      WithLp.toLp 2 (VariationalAnalysis.proximalOp g ⟨γ, hγ.le⟩ (WithLp.ofLp z).1,
        VariationalAnalysis.proximalOp h ⟨γ, hγ.le⟩ (WithLp.ofLp z).2) := by
  have hmax := isMaximalMonotone_minimaxMonotoneOp hg_prop hg_conv hg_lsc hh_prop hh_conv hh_lsc
  symm; rw [hmax.eq_resolvent_iff_mem hγ, mem_minimaxMonotoneOp_iff]
  have hγnn : (0 : ℝ≥0) < ⟨γ, hγ.le⟩ := hγ
  exact ⟨VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hg_prop hg_conv hg_lsc hγnn _,
    VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hh_prop hh_conv hh_lsc hγnn _⟩

/-- Saddle gradient operator $F(x, y) = (\nabla_x \varphi(x, y), -\nabla_y \varphi(x, y))$ on
`WithLp 2 (H₁ × H₂)`. -/
noncomputable def minimaxGradientOp (φ : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    WithLp 2 (H₁ × H₂) :=
  WithLp.toLp 2 (gradient (fun x ↦ φ x (WithLp.ofLp z).2) (WithLp.ofLp z).1,
    -gradient (fun y ↦ φ (WithLp.ofLp z).1 y) (WithLp.ofLp z).2)
theorem minimaxGradientOp_def (φ : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    minimaxGradientOp φ z =
      WithLp.toLp 2 (gradient (fun x ↦ φ x (WithLp.ofLp z).2) (WithLp.ofLp z).1,
        -gradient (fun y ↦ φ (WithLp.ofLp z).1 y) (WithLp.ofLp z).2) := rfl
@[grind =]
theorem minimaxGradientOp_fst (φ : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    (WithLp.ofLp (minimaxGradientOp φ z)).1 =
      gradient (fun x ↦ φ x (WithLp.ofLp z).2) (WithLp.ofLp z).1 := rfl
@[grind =]
theorem minimaxGradientOp_snd (φ : H₁ → H₂ → ℝ) (z : WithLp 2 (H₁ × H₂)) :
    (WithLp.ofLp (minimaxGradientOp φ z)).2 =
      -gradient (fun y ↦ φ (WithLp.ofLp z).1 y) (WithLp.ofLp z).2 := rfl

private lemma gradient_neg_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {y : E} (hf : DifferentiableAt ℝ f y) :
    gradient (fun t ↦ -f t) y = -gradient f y := by
  have h1 : HasFDerivAt (fun t ↦ -f t) (-fderiv ℝ f y) y := hf.hasFDerivAt.neg
  have h2 : HasFDerivAt (fun t ↦ -f t) (InnerProductSpace.toDual ℝ E (-gradient f y)) y := by
    rw [map_neg, toDual_gradient]; exact h1
  simpa only [LinearIsometryEquiv.symm_apply_apply] using h2.hasGradientAt.gradient

/-- First-order necessary optimality condition: every saddle point
$z^\star = (x^\star, y^\star)$ of $\varphi(x, y) + g(x) - h(y)$ belongs to $\mathrm{zer}(A + F)$.
-/
theorem IsMinimaxSaddle.mem_zeroSet_structuredOp {φ : H₁ → H₂ → ℝ} {g : H₁ → EReal}
    {h : H₂ → EReal} {zStar : WithLp 2 (H₁ × H₂)} (hsad : IsMinimaxSaddle φ g h zStar)
    (hg_bot : ∀ x, g x ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hh_bot : ∀ y, h y ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hdiff_x : DifferentiableAt ℝ (fun x ↦ φ x (WithLp.ofLp zStar).2) (WithLp.ofLp zStar).1)
    (hdiff_y : DifferentiableAt ℝ (fun y ↦ φ (WithLp.ofLp zStar).1 y) (WithLp.ofLp zStar).2) :
    zStar ∈ zeroSet (structuredOp (minimaxMonotoneOp g h) (minimaxGradientOp φ)) := by
  rw [isMinimaxSaddle_iff] at hsad
  rcases hsad with ⟨_, hg_top, _, hh_top, hmin, hmax⟩
  rw [mem_zeroSet_structuredOp_iff, mem_minimaxMonotoneOp_iff]
  refine ⟨?_, ?_⟩
  · simpa only [WithLp.ofLp_neg, Prod.fst_neg, minimaxGradientOp_fst] using
      neg_gradient_mem_subdifferential_of_isMinOn hg_bot hg_top hg_conv hdiff_x hmin
  · have hmem := neg_gradient_mem_subdifferential_of_isMinOn hh_bot hh_top hh_conv hdiff_y.neg hmax
    have hgrad_neg :
        gradient (fun y ↦ -φ (WithLp.ofLp zStar).1 y) (WithLp.ofLp zStar).2 =
          -gradient (fun y ↦ φ (WithLp.ofLp zStar).1 y) (WithLp.ofLp zStar).2 :=
      gradient_neg_eq hdiff_y
    change -gradient (fun y ↦ -φ (WithLp.ofLp zStar).1 y) (WithLp.ofLp zStar).2 ∈ _ at hmem
    rw [hgrad_neg, neg_neg] at hmem
    simpa only [WithLp.ofLp_neg, Prod.snd_neg, minimaxGradientOp_snd, neg_neg] using hmem

/-- First-order saddle equivalence: when $\varphi(\cdot, y^\star)$ is
convex and $\varphi(x^\star, \cdot)$ is concave, $z^\star$ is a saddle point if and only if
$z^\star \in \mathrm{zer}(A + F)$. -/
theorem isMinimaxSaddle_iff_mem_zeroSet_structuredOp {φ : H₁ → H₂ → ℝ} {g : H₁ → EReal}
    {h : H₂ → EReal} {zStar : WithLp 2 (H₁ × H₂)}
    (hg_bot : ∀ x, g x ≠ ⊥) (hg_conv : Convex ℝ {q : H₁ × ℝ | g q.1 ≤ q.2})
    (hh_bot : ∀ y, h y ≠ ⊥) (hh_conv : Convex ℝ {q : H₂ × ℝ | h q.1 ≤ q.2})
    (hconv_x : ConvexOn ℝ Set.univ (fun x ↦ φ x (WithLp.ofLp zStar).2))
    (hconc_y : ConcaveOn ℝ Set.univ (fun y ↦ φ (WithLp.ofLp zStar).1 y))
    (hdiff_x : DifferentiableAt ℝ (fun x ↦ φ x (WithLp.ofLp zStar).2) (WithLp.ofLp zStar).1)
    (hdiff_y : DifferentiableAt ℝ (fun y ↦ φ (WithLp.ofLp zStar).1 y) (WithLp.ofLp zStar).2) :
    IsMinimaxSaddle φ g h zStar ↔
      zStar ∈ zeroSet (structuredOp (minimaxMonotoneOp g h) (minimaxGradientOp φ)) := by
  refine ⟨fun hsad ↦ hsad.mem_zeroSet_structuredOp hg_bot hg_conv hh_bot hh_conv hdiff_x hdiff_y,
    fun hmem ↦ ?_⟩
  rw [mem_zeroSet_structuredOp_iff, mem_minimaxMonotoneOp_iff] at hmem
  rcases hmem with ⟨hsub₁, hsub₂⟩
  have hx_mem : -gradient (fun x ↦ φ x (WithLp.ofLp zStar).2) (WithLp.ofLp zStar).1 ∈
      TauCeti.subdifferential (innerₗ H₁) g (WithLp.ofLp zStar).1 := by
    simpa only [WithLp.ofLp_neg, Prod.fst_neg, minimaxGradientOp_fst] using hsub₁
  have hy_mem : -gradient (fun y ↦ -φ (WithLp.ofLp zStar).1 y) (WithLp.ofLp zStar).2 ∈
      TauCeti.subdifferential (innerₗ H₂) h (WithLp.ofLp zStar).2 := by
    rw [gradient_neg_eq hdiff_y, neg_neg]
    simpa only [WithLp.ofLp_neg, Prod.snd_neg, minimaxGradientOp_snd, neg_neg] using hsub₂
  rw [isMinimaxSaddle_iff]
  exact ⟨TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₁) hx_mem,
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H₁) hx_mem,
    TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₂) hy_mem,
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hy_mem,
    isMinOn_add_of_neg_gradient_mem_subdifferential hconv_x hdiff_x hx_mem,
    isMinOn_add_of_neg_gradient_mem_subdifferential hconc_y.neg hdiff_y.neg hy_mem⟩

end MinimaxHilbert

end MinimaxExample

/-! ### Example 2: Continuous $N$-Player Games -/

section GameExample

section GameDefs

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*}

/-- Nash equilibrium predicate for a normal-form loss game where player $i$
minimizes $\mathcal{L}_i(z_i; z_{-i}) = \varphi_i(z) + g_i(z_i)$ over `PiLp 2 E`. -/
def IsNashEquilibrium (φ : ι → PiLp 2 E → ℝ) (g : ∀ i, E i → EReal) (zStar : PiLp 2 E) :
    Prop :=
  (∀ i, g i (zStar i) ≠ ⊥ ∧ g i (zStar i) ≠ ⊤) ∧
    ∀ i (zi : E i),
      (φ i zStar : EReal) + g i (zStar i) ≤
        (φ i (WithLp.toLp 2 (Function.update (WithLp.ofLp zStar) i zi)) : EReal) + g i zi
theorem isNashEquilibrium_def (φ : ι → PiLp 2 E → ℝ) (g : ∀ i, E i → EReal)
    (zStar : PiLp 2 E) :
    IsNashEquilibrium φ g zStar ↔
      (∀ i, g i (zStar i) ≠ ⊥ ∧ g i (zStar i) ≠ ⊤) ∧
        ∀ i (zi : E i),
          (φ i zStar : EReal) + g i (zStar i) ≤
            (φ i (WithLp.toLp 2 (Function.update (WithLp.ofLp zStar) i zi)) : EReal) + g i zi :=
  Iff.rfl
@[grind =]
theorem isNashEquilibrium_iff {φ : ι → PiLp 2 E → ℝ} {g : ∀ i, E i → EReal}
    {zStar : PiLp 2 E} :
    IsNashEquilibrium φ g zStar ↔
      (∀ i, g i (zStar i) ≠ ⊥ ∧ g i (zStar i) ≠ ⊤) ∧
        ∀ i (zi : E i),
          (φ i zStar : EReal) + g i (zStar i) ≤
            (φ i (WithLp.toLp 2 (Function.update (WithLp.ofLp zStar) i zi)) : EReal) + g i zi :=
  Iff.rfl

end GameDefs

section GameOperators

variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Block subdifferential operator $A(z) = (\partial g_i(z_i))_i$ on `PiLp 2 E`.
-/
def gameMonotoneOp (g : ∀ i, E i → EReal) (z : PiLp 2 E) : Set (PiLp 2 E) :=
  {v | ∀ i, v i ∈ TauCeti.subdifferential (innerₗ (E i)) (g i) (z i)}
theorem gameMonotoneOp_def (g : ∀ i, E i → EReal) (z : PiLp 2 E) :
    gameMonotoneOp g z = {v | ∀ i, v i ∈ TauCeti.subdifferential (innerₗ (E i)) (g i) (z i)} :=
  rfl
@[simp, grind =]
theorem mem_gameMonotoneOp_iff {g : ∀ i, E i → EReal} {z v : PiLp 2 E} :
    v ∈ gameMonotoneOp g z ↔ ∀ i, v i ∈ TauCeti.subdifferential (innerₗ (E i)) (g i) (z i) :=
  Iff.rfl

end GameOperators

section GameMaximalMonotone

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- Maximal monotonicity of $A(z) = (\partial g_i(z_i))_i$ on `PiLp 2 E` whenever each $g_i$ is
proper, epigraph-convex, and lower semicontinuous. -/
theorem isMaximalMonotone_gameMonotoneOp {g : ∀ i, E i → EReal}
    (hg_prop : ∀ i, VariationalAnalysis.IsProperPotential (g i))
    (hg_conv : ∀ i, Convex ℝ {q : E i × ℝ | g i q.1 ≤ q.2})
    (hg_lsc : ∀ i, LowerSemicontinuous (g i)) :
    IsMaximalMonotone (gameMonotoneOp g) := by
  classical
  have hA : ∀ i, IsMaximalMonotone (TauCeti.subdifferential (innerₗ (E i)) (g i)) := fun i ↦
    isMaximalMonotone_subdifferential (hg_prop i) (hg_conv i) (hg_lsc i)
  refine ⟨fun x y u v hu hv ↦ ?_, fun x u hrel ↦ ?_⟩
  · rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ (hA i).isSetMonotone (hu i) (hv i)
  · by_contra hnot
    rw [mem_gameMonotoneOp_iff] at hnot; push Not at hnot; obtain ⟨j, hj⟩ := hnot
    choose p hp_mem hp_le hp_lt using fun i ↦
      exists_nonpos_sub_of_isMaximalMonotone (hA i) (x i) (u i)
    let y : PiLp 2 E := WithLp.toLp 2 (fun i ↦ (p i).1)
    let v : PiLp 2 E := WithLp.toLp 2 (fun i ↦ (p i).2)
    have hnonneg : 0 ≤ ⟪x - y, u - v⟫_ℝ := hrel (y := y) (v := v) hp_mem
    have hsum_lt : ∑ i : ι, ⟪x i - y i, u i - v i⟫_ℝ < 0 := by
      simpa only [Finset.sum_const_zero] using
        Finset.sum_lt_sum (fun i _ ↦ hp_le i) ⟨j, Finset.mem_univ j, hp_lt j hj⟩
    rw [PiLp.inner_apply] at hnonneg; exact not_lt_of_ge hnonneg hsum_lt
end GameMaximalMonotone

section GameResolvent
variable {ι : Type*} {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- Coordinatewise proximal resolvent formula for `gameMonotoneOp g`. -/
theorem resolvent_gameMonotoneOp_eq [Finite ι] {g : ∀ i, E i → EReal}
    (hg_prop : ∀ i, VariationalAnalysis.IsProperPotential (g i))
    (hg_conv : ∀ i, Convex ℝ {q : E i × ℝ | g i q.1 ≤ q.2})
    (hg_lsc : ∀ i, LowerSemicontinuous (g i)) {γ : ℝ} (hγ : 0 < γ) (z : PiLp 2 E) :
    resolvent (gameMonotoneOp g) γ z =
      WithLp.toLp 2 (fun i ↦ VariationalAnalysis.proximalOp (g i) ⟨γ, hγ.le⟩ (z i)) := by
  cases nonempty_fintype ι
  have hmax := isMaximalMonotone_gameMonotoneOp hg_prop hg_conv hg_lsc
  symm; rw [hmax.eq_resolvent_iff_mem hγ, mem_gameMonotoneOp_iff]
  intro i; have hγnn : (0 : ℝ≥0) < ⟨γ, hγ.le⟩ := hγ
  exact VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential
    (hg_prop i) (hg_conv i) (hg_lsc i) hγnn (z i)
end GameResolvent

private lemma toLp_update_self {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    (z : PiLp 2 E) (i : ι) :
    WithLp.toLp 2 (Function.update (WithLp.ofLp z) i (z i)) = z := by
  ext j; by_cases hj : j = i <;> simp [hj]

section GameGradient
variable {ι : Type*} [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- Pseudogradient operator $F(z) = (\nabla_{z_i} \varphi_i(z))_i$ on `PiLp 2 E`. -/
noncomputable def gameGradientOp (φ : ι → PiLp 2 E → ℝ) (z : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 (fun i ↦
    gradient (fun w ↦ φ i (WithLp.toLp 2 (Function.update (WithLp.ofLp z) i w))) (z i))
theorem gameGradientOp_def (φ : ι → PiLp 2 E → ℝ) (z : PiLp 2 E) :
    gameGradientOp φ z = WithLp.toLp 2 (fun i ↦
      gradient (fun w ↦ φ i (WithLp.toLp 2 (Function.update (WithLp.ofLp z) i w))) (z i)) := rfl
@[simp, grind =]
theorem gameGradientOp_apply (φ : ι → PiLp 2 E → ℝ) (z : PiLp 2 E) (i : ι) :
    gameGradientOp φ z i =
      gradient (fun w ↦ φ i (WithLp.toLp 2 (Function.update (WithLp.ofLp z) i w))) (z i) := rfl

/-- First-order necessary optimality condition: every Nash equilibrium
$z^\star$ of $\varphi_i(z) + g_i(z_i)$ belongs to $\mathrm{zer}(A + F)$. -/
theorem IsNashEquilibrium.mem_zeroSet_structuredOp {φ : ι → PiLp 2 E → ℝ} {g : ∀ i, E i → EReal}
    {zStar : PiLp 2 E} (hnash : IsNashEquilibrium φ g zStar)
    (hg_bot : ∀ i w, g i w ≠ ⊥) (hg_conv : ∀ i, Convex ℝ {q : E i × ℝ | g i q.1 ≤ q.2})
    (hdiff : ∀ i, DifferentiableAt ℝ
      (fun w ↦ φ i (WithLp.toLp 2 (Function.update (WithLp.ofLp zStar) i w))) (zStar i)) :
    zStar ∈ zeroSet (structuredOp (gameMonotoneOp g) (gameGradientOp φ)) := by
  rw [isNashEquilibrium_iff] at hnash; rw [mem_zeroSet_structuredOp_iff, mem_gameMonotoneOp_iff]
  intro i
  have hmin : ∀ w : E i,
      (φ i (WithLp.toLp 2 (Function.update (WithLp.ofLp zStar) i (zStar i))) : EReal) +
        g i (zStar i) ≤
      (φ i (WithLp.toLp 2 (Function.update (WithLp.ofLp zStar) i w)) : EReal) + g i w := fun w ↦ by
    rw [toLp_update_self]; exact hnash.2 i w
  simpa only [PiLp.neg_apply, gameGradientOp_apply] using
    neg_gradient_mem_subdifferential_of_isMinOn (hg_bot i) (hnash.1 i).2 (hg_conv i)
      (hdiff i) hmin

/-- First-order Nash equilibrium equivalence: when each unilateral loss
section is convex and differentiable, $z^\star$ is a Nash equilibrium iff
$z^\star \in \mathrm{zer}(A + F)$. -/
theorem isNashEquilibrium_iff_mem_zeroSet_structuredOp {φ : ι → PiLp 2 E → ℝ}
    {g : ∀ i, E i → EReal} {zStar : PiLp 2 E}
    (hg_bot : ∀ i w, g i w ≠ ⊥) (hg_conv : ∀ i, Convex ℝ {q : E i × ℝ | g i q.1 ≤ q.2})
    (hconv : ∀ i, ConvexOn ℝ Set.univ
      (fun w ↦ φ i (WithLp.toLp 2 (Function.update (WithLp.ofLp zStar) i w))))
    (hdiff : ∀ i, DifferentiableAt ℝ
      (fun w ↦ φ i (WithLp.toLp 2 (Function.update (WithLp.ofLp zStar) i w))) (zStar i)) :
    IsNashEquilibrium φ g zStar ↔
      zStar ∈ zeroSet (structuredOp (gameMonotoneOp g) (gameGradientOp φ)) := by
  refine ⟨fun hnash ↦ hnash.mem_zeroSet_structuredOp hg_bot hg_conv hdiff, fun hmem ↦ ?_⟩
  rw [mem_zeroSet_structuredOp_iff, mem_gameMonotoneOp_iff] at hmem; rw [isNashEquilibrium_iff]
  refine ⟨fun i ↦ ⟨hg_bot i (zStar i),
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (E i)) (hmem i)⟩, fun i zi ↦ ?_⟩
  have hle := isMinOn_add_of_neg_gradient_mem_subdifferential (hconv i) (hdiff i)
    (by simpa only [PiLp.neg_apply, gameGradientOp_apply] using hmem i) zi
  rwa [toLp_update_self] at hle
end GameGradient

end GameExample

/-! ### Standing-Assumption Non-Vacuity Witness (Non-Monotone 2D Weak MVI) -/

section NonVacuityWitness

/-- Concrete 2D linear non-monotone operator $F(x, y) = (y - x/2,\, -x - y/2)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nonmonotoneRotationOp (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then z 1 - z 0 / 2 else -z 0 - z 1 / 2)
theorem nonmonotoneRotationOp_def (z : EuclideanSpace ℝ (Fin 2)) :
    nonmonotoneRotationOp z =
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then z 1 - z 0 / 2 else -z 0 - z 1 / 2) := rfl
@[simp, grind =]
theorem nonmonotoneRotationOp_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    nonmonotoneRotationOp z 0 = z 1 - z 0 / 2 := rfl
@[simp, grind =]
theorem nonmonotoneRotationOp_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    nonmonotoneRotationOp z 1 = -z 0 - z 1 / 2 := rfl
@[simp]
theorem nonmonotoneRotationOp_zero : nonmonotoneRotationOp 0 = 0 := by
  ext i; fin_cases i <;> simp

private lemma norm_sq_nonmonotoneRotationOp (z : EuclideanSpace ℝ (Fin 2)) :
    ‖nonmonotoneRotationOp z‖ ^ 2 = (5 / 4 : ℝ) * ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [nonmonotoneRotationOp_apply_zero, nonmonotoneRotationOp_apply_one]; ring

private lemma inner_nonmonotoneRotationOp_self (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪nonmonotoneRotationOp z, z⟫_ℝ = -(1 / 2 : ℝ) * ‖z‖ ^ 2 := by
  rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [nonmonotoneRotationOp_apply_zero, nonmonotoneRotationOp_apply_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- `nonmonotoneRotationOp` is `(6 / 5)`-Lipschitz on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_nonmonotoneRotationOp :
    LipschitzWith (6 / 5 : ℝ≥0) nonmonotoneRotationOp := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : nonmonotoneRotationOp z₁ - nonmonotoneRotationOp z₂ =
      nonmonotoneRotationOp (z₁ - z₂) := by
    ext i; fin_cases i <;> simp [sub_div] <;> ring
  have hsq : ‖nonmonotoneRotationOp (z₁ - z₂)‖ ^ 2 ≤ ((6 / 5 : ℝ) * ‖z₁ - z₂‖) ^ 2 := by
    rw [norm_sq_nonmonotoneRotationOp, mul_pow]; nlinarith [sq_nonneg ‖z₁ - z₂‖]
  rw [hsub]
  have hnonneg : 0 ≤ (6 / 5 : ℝ) * ‖z₁ - z₂‖ := by positivity
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg] at habs

/-- `nonmonotoneRotationOp` is not monotone on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isMonotoneOperator_nonmonotoneRotationOp :
    ¬ IsMonotoneOperator nonmonotoneRotationOp := by
  intro hmono
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  have he₀ : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
  have h0 := hmono e₀ 0
  rw [nonmonotoneRotationOp_zero, sub_zero, sub_zero, inner_nonmonotoneRotationOp_self, he₀] at h0
  linarith

/-- The convex normal cone of the closed unit ball in `EuclideanSpace ℝ (Fin 2)` is maximally
monotone. -/
theorem isMaximalMonotone_convexNormalCone_unitClosedBall :
    IsMaximalMonotone
      (VariationalAnalysis.convexNormalCone (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  isMaximalMonotone_convexNormalCone
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall (convex_closedBall 0 1)

/-- The structured sum `convexNormalCone (closedBall 0 1) + nonmonotoneRotationOp` is not
monotone. -/
theorem not_isSetMonotone_structuredOp_closedBall_nonmonotoneRotationOp :
    ¬ IsSetMonotone (structuredOp
      (VariationalAnalysis.convexNormalCone (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
      nonmonotoneRotationOp) := by
  intro hmono
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
  have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg e₀, he₀_norm]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := Metric.mem_closedBall_self zero_le_one
  have hv₁ : nonmonotoneRotationOp e₀ ∈ structuredOp
      (VariationalAnalysis.convexNormalCone (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
      nonmonotoneRotationOp e₀ :=
    mem_structuredOp_iff.mpr ⟨0, VariationalAnalysis.zero_mem_convexNormalCone he₀_mem, zero_add _⟩
  have hv₂ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ structuredOp
      (VariationalAnalysis.convexNormalCone (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
      nonmonotoneRotationOp 0 :=
    mem_structuredOp_iff.mpr ⟨0, VariationalAnalysis.zero_mem_convexNormalCone h0_mem, by simp⟩
  have hineq := hmono hv₁ hv₂
  rw [sub_zero, sub_zero, real_inner_comm, inner_nonmonotoneRotationOp_self, he₀_norm] at hineq
  linarith

private lemma mem_convexNormalCone_unitClosedBall_eq_norm_smul
    {z u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ VariationalAnalysis.convexNormalCone
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) z) :
    u = ‖u‖ • z := by
  have hz_le : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let y : EuclideanSpace ℝ (Fin 2) := ‖u‖⁻¹ • u
    have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hnorm_in := hu.2 y hy_mem
    have huy : ⟪u, y⟫_ℝ = ‖u‖ := by
      dsimp only [y]; rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hu_pos.ne']
    rw [inner_sub_right, huy] at hnorm_in
    have hcs : ⟪u, z⟫_ℝ ≤ ‖u‖ := by
      calc ⟪u, z⟫_ℝ ≤ ‖u‖ * ‖z‖ := real_inner_le_norm u z
        _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left hz_le hu_pos.le
        _ = ‖u‖ := mul_one _
    have huz : ⟪u, z⟫_ℝ = ‖u‖ := le_antisymm hcs (by linarith)
    have hsq : ‖u - ‖u‖ • z‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hu_pos.le, huz]
      have hzsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      nlinarith [sq_nonneg ‖u‖]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (u - ‖u‖ • z)]))

/-- Zero set characterization for `convexNormalCone (closedBall 0 1) + nonmonotoneRotationOp`. -/
theorem zeroSet_structuredOp_closedBall_nonmonotoneRotationOp :
    zeroSet (structuredOp
      (VariationalAnalysis.convexNormalCone (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
      nonmonotoneRotationOp) = {0} := by
  ext z
  rw [mem_zeroSet_structuredOp_iff, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · have heq := mem_convexNormalCone_unitClosedBall_eq_norm_smul hz
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq
    simp only [PiLp.neg_apply, nonmonotoneRotationOp_apply_zero, nonmonotoneRotationOp_apply_one,
      PiLp.smul_apply, smul_eq_mul] at h0 h1
    have hsum : -(z 0 ^ 2 + z 1 ^ 2) = 0 := by linear_combination z 1 * h0 - z 0 * h1
    have hz0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have hz1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    ext i; fin_cases i <;> simp [hz0, hz1]
  · subst hz; rw [nonmonotoneRotationOp_zero, neg_zero]
    exact VariationalAnalysis.zero_mem_convexNormalCone (Metric.mem_closedBall_self zero_le_one)

/-- Constrained non-monotone Weak MVI witness:
`structuredOp (convexNormalCone (closedBall 0 1)) nonmonotoneRotationOp` satisfies
`SatisfiesWeakMVI` on `{0}` with negative parameter $\rho = -2 / 5 > -1 / (2 L)$. -/
theorem satisfiesWeakMVI_closedBall_nonmonotoneRotationOp :
    SatisfiesWeakMVI (structuredOp
      (VariationalAnalysis.convexNormalCone (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
      nonmonotoneRotationOp) {0} (-2 / 5) := by
  refine ⟨⟨0, Set.mem_singleton 0⟩,
    by rw [zeroSet_structuredOp_closedBall_nonmonotoneRotationOp], ?_⟩
  rintro _ rfl z v hv
  rw [mem_structuredOp_iff] at hv; obtain ⟨u, hu, rfl⟩ := hv
  have hu_eq : u = ‖u‖ • z := mem_convexNormalCone_unitClosedBall_eq_norm_smul hu
  let c : ℝ := ‖u‖; have hc : 0 ≤ c := norm_nonneg u
  have hcomm : ⟪z, nonmonotoneRotationOp z⟫_ℝ = ⟪nonmonotoneRotationOp z, z⟫_ℝ :=
    real_inner_comm _ _
  have hv_sq : ‖u + nonmonotoneRotationOp z‖ ^ 2 = (c ^ 2 - c + 5 / 4) * ‖z‖ ^ 2 := by
    rw [norm_add_sq_real, hu_eq, norm_smul, Real.norm_of_nonneg hc, real_inner_smul_left, hcomm,
      inner_nonmonotoneRotationOp_self, norm_sq_nonmonotoneRotationOp]
    dsimp only [c]; ring
  have hinner : ⟪u + nonmonotoneRotationOp z, z - 0⟫_ℝ = (c - 1 / 2) * ‖z‖ ^ 2 := by
    rw [sub_zero, inner_add_left, hu_eq, real_inner_smul_left, real_inner_self_eq_norm_sq,
      inner_nonmonotoneRotationOp_self]
    dsimp only [c]; ring
  rw [hv_sq, hinner]
  have hquad : 0 ≤ (2 / 5 : ℝ) * c ^ 2 + (3 / 5 : ℝ) * c := by positivity
  nlinarith [sq_nonneg ‖z‖]

/-- Unconstrained non-monotone Weak MVI witness (`A = ofFun 0`):
`structuredOp (ofFun 0) nonmonotoneRotationOp` satisfies `SatisfiesWeakMVI` on `{0}` with
$\rho = -2 / 5$. -/
theorem satisfiesWeakMVI_zero_nonmonotoneRotationOp :
    SatisfiesWeakMVI (structuredOp
      (ofFun (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
      nonmonotoneRotationOp) {0} (-2 / 5) := by
  refine ⟨⟨0, Set.mem_singleton 0⟩, ?_, ?_⟩
  · intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    rw [mem_zeroSet_structuredOp_iff, nonmonotoneRotationOp_zero, neg_zero]; rfl
  · rintro _ rfl z v hv
    rw [mem_structuredOp_iff] at hv; obtain ⟨u, hu, rfl⟩ := hv
    rw [mem_ofFun_iff] at hu; subst hu
    simp only [Pi.zero_apply, zero_add, sub_zero, norm_sq_nonmonotoneRotationOp,
      inner_nonmonotoneRotationOp_self]
    nlinarith [sq_nonneg ‖z‖]

/-- Joint intended-domain non-vacuity check for standing assumptions:
there exist a maximally monotone operator $A$, an $L$-Lipschitz non-monotone operator $F$, and a
negative weak-MVI parameter $\rho \in (-\frac{1}{2L}, 0)$ such that $A + F$ is non-monotone and
satisfies `SatisfiesWeakMVI (structuredOp A F) (zeroSet (structuredOp A F)) ρ`. -/
theorem exists_nonmonotone_weakMVI_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (L : ℝ≥0) (ρ : ℝ),
      IsMaximalMonotone A ∧ LipschitzWith L F ∧ 0 < L ∧ -(1 / (2 * (L : ℝ))) < ρ ∧ ρ < 0 ∧
        ¬ IsSetMonotone (structuredOp A F) ∧
        SatisfiesWeakMVI (structuredOp A F) (zeroSet (structuredOp A F)) ρ := by
  refine ⟨VariationalAnalysis.convexNormalCone (Metric.closedBall 0 1), nonmonotoneRotationOp,
    6 / 5, -2 / 5, isMaximalMonotone_convexNormalCone_unitClosedBall,
    lipschitzWith_nonmonotoneRotationOp, by norm_num, by norm_num, by norm_num,
    not_isSetMonotone_structuredOp_closedBall_nonmonotoneRotationOp, ?_⟩
  rw [zeroSet_structuredOp_closedBall_nonmonotoneRotationOp]
  exact satisfiesWeakMVI_closedBall_nonmonotoneRotationOp

end NonVacuityWitness

end Papers.arxiv_2302_09831

end
