module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v1),
   https://arxiv.org/abs/2309.01928v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2309_01928.Defs
import Mathlib.Tactic.Linarith

/-!
# Quantum Trace, Hilbert Marginal Bounds, and Pitowsky Approximation (`arXiv:2309.01928v1`)

This module formalizes the Hilbert-space trace/projection operators, the general Hilbert marginal
bound underlying the Theorem 9 boundary caveat, and Section 6, Lemma 8 of László E. Szabó, Márton
Gömöri, and Zalán Gyenis, *Questionable and Unquestionable in Quantum Mechanics*
(`arXiv:2309.01928v1`):

1. **Pure-state rank-1 operators and quantum trace**:
   `pureStateOp`, `quantumTrace`, `quantumTrace_eq_inner`, `subspaceProjOp`,
   `quantumTrace_subspaceProjOp_eq_inner`, `quantumTrace_subspaceProjOp`.
2. **General Hilbert-space marginal bound**:
   `hilbertProjProb_eq_re_inner` and `errata_hilbert_marginal_bound` for arbitrary real or complex,
   finite- or infinite-dimensional Hilbert spaces (`[RCLike 𝕜]` and `ClosedSubmodule 𝕜 H`), plus
   the finite-dimensional trace specialization `errata_quantum_representation_marginal_bound`.
3. **Section 6, Lemma 8**:
   Pitowsky's quantum approximation construction `exists_hilbert_approx_of_mem_lPolytope` showing
   every $\vec{f} \in l(M, S)$ is arbitrarily well approximated by trace probabilities of closed
   subspaces in a finite-dimensional real Euclidean space.

## Formalization Notes

See `QuantumRepresentation.lean` and `README.md#formalization-notes` for how
`errata_hilbert_marginal_bound` refutes
unrestricted $\varepsilon$-approximation in Theorem 9 when $\mathfrak{P} \ne \emptyset$.
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

open scoped RealInnerProductSpace

lemma euclidean_inner_eq {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫ = ∑ i : ι, x i * y i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  change y i * x i = x i * y i; ring

lemma euclidean_sum_apply {ι α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ ι) (c : ι) : (∑ a ∈ s, f a) c = ∑ a ∈ s, f a c := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ _ => simp

/-- The rank-1 pure-state operator $P_\Psi = |\Psi\rangle\langle\Psi|$ associated with a vector
$\Psi$ in a finite-dimensional real Euclidean space, acting as
$v \mapsto \langle \Psi, v \rangle \Psi$. -/
noncomputable def pureStateOp {ι : Type*} [Fintype ι] (Ψ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun v := ⟪Ψ, v⟫ • Ψ
  map_add' u v := by rw [inner_add_right, add_smul]
  map_smul' c v := by rw [real_inner_smul_right, RingHom.id_apply, mul_smul]

lemma pureStateOp_def {ι : Type*} [Fintype ι] (Ψ : EuclideanSpace ℝ ι) :
    pureStateOp Ψ =
      { toFun := fun v ↦ ⟪Ψ, v⟫ • Ψ
        map_add' := fun u v ↦ by rw [inner_add_right, add_smul]
        map_smul' := fun c v ↦ by rw [real_inner_smul_right, RingHom.id_apply, mul_smul] } := rfl

@[simp, grind =]
lemma pureStateOp_apply {ι : Type*} [Fintype ι] (Ψ v : EuclideanSpace ℝ ι) :
    pureStateOp Ψ v = ⟪Ψ, v⟫ • Ψ := rfl

/-- The quantum trace expectation $\mathrm{tr}(P_\Psi A)$ of a linear operator $A$ in the pure
state $P_\Psi = |\Psi\rangle\langle\Psi|$. -/
noncomputable def quantumTrace {ι : Type*} [Fintype ι]
    (Ψ : EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ ι) (pureStateOp Ψ ∘ₗ A)

lemma quantumTrace_def {ι : Type*} [Fintype ι]
    (Ψ : EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :
    quantumTrace Ψ A = LinearMap.trace ℝ (EuclideanSpace ℝ ι) (pureStateOp Ψ ∘ₗ A) := rfl

/-- The quantum trace $\mathrm{tr}(P_\Psi A)$ coincides with the inner product
$\langle \Psi, A\Psi \rangle$. -/
theorem quantumTrace_eq_inner {ι : Type*} [Fintype ι]
    (Ψ : EuclideanSpace ℝ ι) (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) :
    quantumTrace Ψ A = ⟪Ψ, A Ψ⟫ := by
  classical
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  rw [quantumTrace_def, LinearMap.trace_eq_matrix_trace ℝ b (pureStateOp Ψ ∘ₗ A)]
  change (∑ i : ι, LinearMap.toMatrix b b (pureStateOp Ψ ∘ₗ A) i i) = ⟪Ψ, A Ψ⟫
  have hsum :
      (∑ i : ι, LinearMap.toMatrix b b (pureStateOp Ψ ∘ₗ A) i i) =
        ∑ i : ι, ⟪Ψ, A ((Ψ i) • b i)⟫ := by
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [LinearMap.toMatrix_apply, LinearMap.comp_apply, pureStateOp_apply]
    change (EuclideanSpace.basisFun ι ℝ).repr (⟪Ψ, A (b i)⟫ • Ψ) i = ⟪Ψ, A ((Ψ i) • b i)⟫
    rw [EuclideanSpace.basisFun_repr, PiLp.smul_apply, smul_eq_mul, map_smul,
      real_inner_smul_right, mul_comm]
  rw [hsum, ← inner_sum, ← map_sum]
  have hΨ : (∑ i : ι, (Ψ i) • b i) = Ψ := by
    simpa [b, EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun ι ℝ).sum_repr Ψ
  rw [hΨ]

/-- The orthogonal projection onto a subspace $K \subseteq \mathbb{R}^\iota$ viewed as a linear
endomorphism. -/
noncomputable def subspaceProjOp {ι : Type*} [Fintype ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
  K.starProjection.toLinearMap

lemma subspaceProjOp_def {ι : Type*} [Fintype ι] (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    subspaceProjOp K = K.starProjection.toLinearMap := rfl

@[simp, grind =]
lemma subspaceProjOp_apply {ι : Type*} [Fintype ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) (v : EuclideanSpace ℝ ι) :
    subspaceProjOp K v = K.starProjection v := rfl

/-- The quantum trace $\mathrm{tr}(P_\Psi E_K)$ of an orthogonal projection operator $E_K$ equals
the inner product $\langle \Psi, E_K \Psi \rangle$. -/
theorem quantumTrace_subspaceProjOp_eq_inner {ι : Type*} [Fintype ι]
    (Ψ : EuclideanSpace ℝ ι) (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    quantumTrace Ψ (subspaceProjOp K) = ⟪Ψ, K.starProjection Ψ⟫ := by
  rw [quantumTrace_eq_inner, subspaceProjOp_apply]

/-- The quantum trace $\mathrm{tr}(P_\Psi E_K)$ of an orthogonal projection operator $E_K$ equals
the squared norm $\|E_K \Psi\|^2$. -/
theorem quantumTrace_subspaceProjOp {ι : Type*} [Fintype ι]
    (Ψ : EuclideanSpace ℝ ι) (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    quantumTrace Ψ (subspaceProjOp K) = ‖K.starProjection Ψ‖ ^ 2 := by
  calc
    quantumTrace Ψ (subspaceProjOp K) = ⟪Ψ, K.starProjection Ψ⟫ :=
      quantumTrace_subspaceProjOp_eq_inner Ψ K
    _ = ⟪Ψ, K.starProjection (K.starProjection Ψ)⟫ := by
      rw [Submodule.starProjection_eq_self_iff.2 (K.starProjection_apply_mem Ψ)]
    _ = ⟪K.starProjection Ψ, K.starProjection Ψ⟫ :=
      (K.inner_starProjection_left_eq_right Ψ (K.starProjection Ψ)).symm
    _ = ‖K.starProjection Ψ‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- For any closed subspace $K$ of an arbitrary real or complex Hilbert space $H$, the Born
projection probability $\mathrm{Re}\langle \Psi, E_K \Psi \rangle_{\mathbb{k}}$ coincides with
$\|E_K \Psi\|^2$. -/
theorem hilbertProjProb_eq_re_inner {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (Ψ : H) (K : ClosedSubmodule 𝕜 H) :
    ‖(K : Submodule 𝕜 H).starProjection Ψ‖ ^ 2 =
      RCLike.re (inner 𝕜 Ψ ((K : Submodule 𝕜 H).starProjection Ψ)) := by
  let M : Submodule 𝕜 H := (K : Submodule 𝕜 H)
  let v : H := M.starProjection Ψ
  have hv : inner 𝕜 (Ψ - v) v = 0 :=
    M.starProjection_inner_eq_zero Ψ v (M.starProjection_apply_mem Ψ)
  rw [inner_sub_left, sub_eq_zero] at hv
  exact (hv ▸ inner_self_eq_norm_sq (𝕜 := 𝕜) v).symm

/-- **Hilbert marginal bound (arbitrary real or complex Hilbert space, any dimension)**:
For any closed subspace $E_1$ and orthogonal closed subspaces $E_{2,1} \perp E_{2,2}$ in any
real or complex Hilbert space $H$ (finite- or infinite-dimensional), the projection probabilities
onto the closed meets satisfy
$\|E_{E_1 \cap E_{2,1}} \Psi\|^2 + \|E_{E_1 \cap E_{2,2}} \Psi\|^2 \le \|E_{E_1} \Psi\|^2$. -/
theorem errata_hilbert_marginal_bound {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (Ψ : H) (E₁ E₂₁ E₂₂ : ClosedSubmodule 𝕜 H)
    (horth : (E₂₁ : Submodule 𝕜 H) ⟂ (E₂₂ : Submodule 𝕜 H)) :
    ‖((E₁ ⊓ E₂₁ : ClosedSubmodule 𝕜 H) : Submodule 𝕜 H).starProjection Ψ‖ ^ 2 +
      ‖((E₁ ⊓ E₂₂ : ClosedSubmodule 𝕜 H) : Submodule 𝕜 H).starProjection Ψ‖ ^ 2 ≤
      ‖(E₁ : Submodule 𝕜 H).starProjection Ψ‖ ^ 2 := by
  let K₁ : Submodule 𝕜 H := ((E₁ ⊓ E₂₁ : ClosedSubmodule 𝕜 H) : Submodule 𝕜 H)
  let K₂ : Submodule 𝕜 H := ((E₁ ⊓ E₂₂ : ClosedSubmodule 𝕜 H) : Submodule 𝕜 H)
  let M₁ : Submodule 𝕜 H := (E₁ : Submodule 𝕜 H)
  let v : H := M₁.starProjection Ψ
  let v₁ : H := K₁.starProjection Ψ
  let v₂ : H := K₂.starProjection Ψ
  have hv₁_E₁ : v₁ ∈ M₁ := (Submodule.mem_inf.1 (K₁.starProjection_apply_mem Ψ)).1
  have hv₂_E₁ : v₂ ∈ M₁ := (Submodule.mem_inf.1 (K₂.starProjection_apply_mem Ψ)).1
  have hv₁_E₂₁ : v₁ ∈ (E₂₁ : Submodule 𝕜 H) :=
    (Submodule.mem_inf.1 (K₁.starProjection_apply_mem Ψ)).2
  have hv₂_E₂₂ : v₂ ∈ (E₂₂ : Submodule 𝕜 H) :=
    (Submodule.mem_inf.1 (K₂.starProjection_apply_mem Ψ)).2
  have hv₁₂_orth : inner 𝕜 v₁ v₂ = 0 := Submodule.IsOrtho.inner_eq horth hv₁_E₂₁ hv₂_E₂₂
  have hv₂₁_orth : inner 𝕜 v₂ v₁ = 0 := Submodule.IsOrtho.inner_eq horth.symm hv₂_E₂₂ hv₁_E₂₁
  have hvv₁ : inner 𝕜 v v₁ = inner 𝕜 v₁ v₁ := by
    have h1 : inner 𝕜 (Ψ - v) v₁ = 0 := M₁.starProjection_inner_eq_zero Ψ v₁ hv₁_E₁
    have h2 : inner 𝕜 (Ψ - v₁) v₁ = 0 :=
      K₁.starProjection_inner_eq_zero Ψ v₁ (K₁.starProjection_apply_mem Ψ)
    rw [inner_sub_left, sub_eq_zero] at h1 h2
    exact h1.symm.trans h2
  have hvv₂ : inner 𝕜 v v₂ = inner 𝕜 v₂ v₂ := by
    have h1 : inner 𝕜 (Ψ - v) v₂ = 0 := M₁.starProjection_inner_eq_zero Ψ v₂ hv₂_E₁
    have h2 : inner 𝕜 (Ψ - v₂) v₂ = 0 :=
      K₂.starProjection_inner_eq_zero Ψ v₂ (K₂.starProjection_apply_mem Ψ)
    rw [inner_sub_left, sub_eq_zero] at h1 h2
    exact h1.symm.trans h2
  have horth_rem : inner 𝕜 (v - (v₁ + v₂)) (v₁ + v₂) = 0 := by
    simp only [inner_sub_left, inner_add_left, inner_add_right, hvv₁, hvv₂, hv₁₂_orth, hv₂₁_orth]
    ring
  have hpyth₁ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v - (v₁ + v₂)) (v₁ + v₂)
    horth_rem
  rw [sub_add_cancel] at hpyth₁
  have hpyth₂ := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v₁ v₂ hv₁₂_orth
  have hrem_nonneg : 0 ≤ ‖v - (v₁ + v₂)‖ * ‖v - (v₁ + v₂)‖ := mul_self_nonneg _
  change ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 ≤ ‖v‖ ^ 2
  rw [sq ‖v₁‖, sq ‖v₂‖, sq ‖v‖]
  linarith

/-- Finite-dimensional Euclidean specialization of `errata_hilbert_marginal_bound`: for any
subspace $E_1$ and orthogonal subspaces $E_{2,1} \perp E_{2,2}$ in $\mathbb{R}^\iota$,
$\mathrm{tr}(P_\Psi E_{E_1 \cap E_{2,1}}) + \mathrm{tr}(P_\Psi E_{E_1 \cap E_{2,2}}) \le
\mathrm{tr}(P_\Psi E_{E_1})$. -/
theorem errata_quantum_representation_marginal_bound {ι : Type*} [Fintype ι]
    (Ψ : EuclideanSpace ℝ ι) (E₁ E₂₁ E₂₂ : Submodule ℝ (EuclideanSpace ℝ ι))
    (horth : E₂₁ ⟂ E₂₂) :
    quantumTrace Ψ (subspaceProjOp (E₁ ⊓ E₂₁)) + quantumTrace Ψ (subspaceProjOp (E₁ ⊓ E₂₂)) ≤
      quantumTrace Ψ (subspaceProjOp E₁) := by
  let C₁ : ClosedSubmodule ℝ (EuclideanSpace ℝ ι) := ⟨E₁, E₁.isClosed_of_finiteDimensional⟩
  let C₂₁ : ClosedSubmodule ℝ (EuclideanSpace ℝ ι) := ⟨E₂₁, E₂₁.isClosed_of_finiteDimensional⟩
  let C₂₂ : ClosedSubmodule ℝ (EuclideanSpace ℝ ι) := ⟨E₂₂, E₂₂.isClosed_of_finiteDimensional⟩
  rw [quantumTrace_subspaceProjOp, quantumTrace_subspaceProjOp, quantumTrace_subspaceProjOp]
  exact errata_hilbert_marginal_bound Ψ C₁ C₂₁ C₂₂ horth

namespace OperationalSetup

/-! ### Section 6, Lemma 8: Pitowsky Approximation on $l(M, S)$ -/

/-- The underlying finite set of outcomes associated with a state coordinate $u \in I^M \sqcup S$:
the singleton $\{x\}$ for $u = \mathrm{inl}\, x$ and the conjunction $s$ for
$u = \mathrm{inr}\, s$. -/
def elemsOf {S : OperationalSetup} : S.StateIdx → Finset S.OutcomeIdx
  | Sum.inl x => {x}
  | Sum.inr s => s.1

@[simp, grind =]
lemma elemsOf_inl {S : OperationalSetup} (x : S.OutcomeIdx) :
    S.elemsOf (Sum.inl x) = {x} := rfl

@[simp, grind =]
lemma elemsOf_inr {S : OperationalSetup} (s : S.possibleOutcomeConj) :
    S.elemsOf (Sum.inr s) = s.1 := rfl

lemma one_le_card_elemsOf {S : OperationalSetup} (u : S.StateIdx) :
    1 ≤ (S.elemsOf u).card := by
  rcases u with x | s
  · simp
  · have h2 : 2 ≤ s.1.card := (mem_possibleOutcomeConj.1 s.2).1
    simp only [elemsOf_inr]; omega

lemma card_elemsOf_le {S : OperationalSetup} (u : S.StateIdx) :
    (S.elemsOf u).card ≤ Fintype.card S.OutcomeIdx :=
  Finset.card_le_univ (S.elemsOf u)

lemma elemsOf_injective (S : OperationalSetup) : Function.Injective S.elemsOf := by
  intro u v huv
  rcases u with x | s <;> rcases v with y | t
  · simp only [elemsOf_inl, Finset.singleton_inj] at huv; rw [huv]
  · exfalso
    have hcard : ({x} : Finset S.OutcomeIdx).card = t.1.card := congrArg Finset.card huv
    have ht : 2 ≤ t.1.card := (mem_possibleOutcomeConj.1 t.2).1
    simp at hcard; omega
  · exfalso
    have hcard : s.1.card = ({y} : Finset S.OutcomeIdx).card := congrArg Finset.card huv
    have hs : 2 ≤ s.1.card := (mem_possibleOutcomeConj.1 s.2).1
    simp at hcard; omega
  · simp only [elemsOf_inr] at huv; exact congrArg Sum.inr (Subtype.ext huv)

lemma lPolytope_bounds {S : OperationalSetup} {f : S.StateVec} (hf : f ∈ S.lPolytope)
    (u : S.StateIdx) : 0 ≤ f u ∧ f u ≤ 1 := by
  rcases (mem_lPolytope_iff.1 hf) with ⟨hbnd, hnonneg, hmono⟩
  rcases u with x | s
  · exact hbnd x
  · refine ⟨hnonneg s, ?_⟩
    have hs_card : 2 ≤ s.1.card := (mem_possibleOutcomeConj.1 s.2).1
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < s.1.card)
    exact le_trans (hmono.le_single s hx) (hbnd x).2

lemma lPolytope_anti {S : OperationalSetup} {f : S.StateVec} (hf : f ∈ S.lPolytope)
    {u v : S.StateIdx} (hsub : S.elemsOf u ⊆ S.elemsOf v) : f v ≤ f u := by
  rcases (mem_lPolytope_iff.1 hf) with ⟨_, _, hmono⟩
  rcases u with x | s' <;> rcases v with y | s
  · simp only [elemsOf_inl, Finset.singleton_subset_iff, Finset.mem_singleton] at hsub
    subst hsub; exact le_rfl
  · simp only [elemsOf_inl, elemsOf_inr, Finset.singleton_subset_iff] at hsub
    exact hmono.le_single s hsub
  · exfalso
    simp only [elemsOf_inr, elemsOf_inl] at hsub
    have hle : s'.1.card ≤ ({y} : Finset S.OutcomeIdx).card := Finset.card_le_card hsub
    have hs' : 2 ≤ s'.1.card := (mem_possibleOutcomeConj.1 s'.2).1
    simp at hle; omega
  · simp only [elemsOf_inr] at hsub; exact hmono.le_subconj hsub

private noncomputable def rankNat (S : OperationalSetup) (u : S.StateIdx) : ℕ :=
  (Fintype.card S.OutcomeIdx - (S.elemsOf u).card) * (Fintype.card S.StateIdx + 1) +
    (Fintype.equivFin S.StateIdx u).1

private lemma rankNat_injective (S : OperationalSetup) : Function.Injective S.rankNat := by
  intro u v huv
  let B := Fintype.card S.StateIdx + 1
  let a₁ := Fintype.card S.OutcomeIdx - (S.elemsOf u).card
  let b₁ := (Fintype.equivFin S.StateIdx u).1
  let a₂ := Fintype.card S.OutcomeIdx - (S.elemsOf v).card
  let b₂ := (Fintype.equivFin S.StateIdx v).1
  have hb₁ : b₁ < B := Nat.lt_succ_of_lt (Fintype.equivFin S.StateIdx u).2
  have hb₂ : b₂ < B := Nat.lt_succ_of_lt (Fintype.equivFin S.StateIdx v).2
  have heq : a₁ * B + b₁ = a₂ * B + b₂ := huv
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (a₁ + 1) * B ≤ a₂ * B := Nat.mul_le_mul_right B hlt
      rw [Nat.add_mul, Nat.one_mul] at hle; omega
    · have hle : (a₂ + 1) * B ≤ a₁ * B := Nat.mul_le_mul_right B hgt
      rw [Nat.add_mul, Nat.one_mul] at hle; omega
  have hb : b₁ = b₂ := by rw [ha] at heq; omega
  exact (Fintype.equivFin S.StateIdx).injective (Fin.ext hb)

private lemma rankNat_strictAnti {S : OperationalSetup} {u v : S.StateIdx}
    (hss : S.elemsOf u ⊂ S.elemsOf v) : S.rankNat v < S.rankNat u := by
  let B := Fintype.card S.StateIdx + 1
  let a₁ := Fintype.card S.OutcomeIdx - (S.elemsOf u).card
  let b₁ := (Fintype.equivFin S.StateIdx u).1
  let a₂ := Fintype.card S.OutcomeIdx - (S.elemsOf v).card
  let b₂ := (Fintype.equivFin S.StateIdx v).1
  have hcard_lt : (S.elemsOf u).card < (S.elemsOf v).card := Finset.card_lt_card hss
  have hcard_le : (S.elemsOf v).card ≤ Fintype.card S.OutcomeIdx := S.card_elemsOf_le v
  have hmul : (a₂ + 1) * B ≤ a₁ * B := Nat.mul_le_mul_right B (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hb₂ : b₂ < B := Nat.lt_succ_of_lt (Fintype.equivFin S.StateIdx v).2
  change a₂ * B + b₂ < a₁ * B + b₁; omega

private lemma rankNat_lt (S : OperationalSetup) (u : S.StateIdx) :
    S.rankNat u + 1 < (Fintype.card S.OutcomeIdx + 1) * (Fintype.card S.StateIdx + 1) := by
  let B := Fintype.card S.StateIdx + 1
  let a₁ := Fintype.card S.OutcomeIdx - (S.elemsOf u).card
  let b₁ := (Fintype.equivFin S.StateIdx u).1
  have hmul : a₁ * B ≤ Fintype.card S.OutcomeIdx * B :=
    Nat.mul_le_mul_right B (Nat.sub_le _ _)
  have hb₁ : b₁ + 1 < B := Nat.add_lt_add_right (Fintype.equivFin S.StateIdx u).2 1
  have htot : (Fintype.card S.OutcomeIdx + 1) * B = Fintype.card S.OutcomeIdx * B + B := by
    rw [Nat.add_mul, Nat.one_mul]
  change a₁ * B + b₁ + 1 < (Fintype.card S.OutcomeIdx + 1) * B; omega

private noncomputable def baseProfile (S : OperationalSetup) (u : S.StateIdx) : ℝ :=
  ((S.rankNat u + 1 : ℕ) : ℝ) /
    (((Fintype.card S.OutcomeIdx + 1) * (Fintype.card S.StateIdx + 1) : ℕ) : ℝ)

private lemma baseProfile_bounds (S : OperationalSetup) (u : S.StateIdx) :
    0 < S.baseProfile u ∧ S.baseProfile u < 1 := by
  have hdenom :
      (0 : ℝ) < (((Fintype.card S.OutcomeIdx + 1) * (Fintype.card S.StateIdx + 1) : ℕ) : ℝ) := by
    positivity
  have hlt :
      ((S.rankNat u + 1 : ℕ) : ℝ) <
        (((Fintype.card S.OutcomeIdx + 1) * (Fintype.card S.StateIdx + 1) : ℕ) : ℝ) := by
    exact_mod_cast S.rankNat_lt u
  exact ⟨div_pos (by positivity) hdenom, (div_lt_one hdenom).2 hlt⟩

private lemma baseProfile_injective (S : OperationalSetup) :
    Function.Injective S.baseProfile := by
  intro u v huv
  have hdenom :
      (0 : ℝ) < (((Fintype.card S.OutcomeIdx + 1) * (Fintype.card S.StateIdx + 1) : ℕ) : ℝ) := by
    positivity
  have hnum : ((S.rankNat u + 1 : ℕ) : ℝ) = ((S.rankNat v + 1 : ℕ) : ℝ) :=
    (div_left_inj₀ hdenom.ne').1 huv
  have hnat : S.rankNat u + 1 = S.rankNat v + 1 := by exact_mod_cast hnum
  exact S.rankNat_injective (by omega)

private lemma baseProfile_strictAnti {S : OperationalSetup} {u v : S.StateIdx}
    (hss : S.elemsOf u ⊂ S.elemsOf v) : S.baseProfile v < S.baseProfile u := by
  have hlt : ((S.rankNat v + 1 : ℕ) : ℝ) < ((S.rankNat u + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_lt_add_right (S.rankNat_strictAnti hss) 1
  exact div_lt_div_of_pos_right hlt (by positivity)

private noncomputable def minPosGap {S : OperationalSetup} (f : S.StateVec) : ℝ :=
  let gaps := ((Finset.univ : Finset (S.StateIdx × S.StateIdx)).image
    (fun p ↦ |f p.1 - f p.2|)).filter (0 < ·)
  if h : gaps.Nonempty then gaps.min' h else 1

private lemma minPosGap_pos {S : OperationalSetup} (f : S.StateVec) : 0 < minPosGap f := by
  dsimp [minPosGap]; split_ifs with h
  · exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
  · norm_num

private lemma minPosGap_le_of_ne {S : OperationalSetup} (f : S.StateVec)
    {u v : S.StateIdx} (hne : f u ≠ f v) : minPosGap f ≤ |f u - f v| := by
  let gaps := ((Finset.univ : Finset (S.StateIdx × S.StateIdx)).image
    (fun p ↦ |f p.1 - f p.2|)).filter (0 < ·)
  have hmem : |f u - f v| ∈ gaps := by
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨(u, v), Finset.mem_univ _, rfl⟩, abs_pos.2 (sub_ne_zero.2 hne)⟩
  have hne_gaps : gaps.Nonempty := ⟨|f u - f v|, hmem⟩
  change (if h : gaps.Nonempty then gaps.min' h else 1) ≤ |f u - f v|
  simp only [hne_gaps, ↓reduceDIte]; exact Finset.min'_le gaps _ hmem

private noncomputable def pertDelta {S : OperationalSetup} (f : S.StateVec) (ε : ℝ) : ℝ :=
  min (min (ε / 2) (1 / 4)) (minPosGap f / 4)

private lemma pertDelta_pos {S : OperationalSetup} (f : S.StateVec) {ε : ℝ} (hε : 0 < ε) :
    0 < pertDelta f ε := by
  have hgap : 0 < minPosGap f := minPosGap_pos f
  dsimp [pertDelta]; positivity

private noncomputable def pertVec {S : OperationalSetup} (f : S.StateVec) (ε : ℝ)
    (u : S.StateIdx) : ℝ := (1 - pertDelta f ε) * f u + pertDelta f ε * S.baseProfile u

private lemma pertVec_bounds {S : OperationalSetup} {f : S.StateVec} (hf : f ∈ S.lPolytope)
    {ε : ℝ} (hε : 0 < ε) (u : S.StateIdx) : 0 < pertVec f ε u ∧ pertVec f ε u < 1 := by
  have hδ_pos := pertDelta_pos f hε
  have hδ_le : pertDelta f ε ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hf_bnd := lPolytope_bounds hf u; have hb_bnd := S.baseProfile_bounds u
  dsimp [pertVec]; constructor <;> nlinarith

private lemma pertVec_approx {S : OperationalSetup} {f : S.StateVec} (hf : f ∈ S.lPolytope)
    {ε : ℝ} (hε : 0 < ε) (u : S.StateIdx) : |pertVec f ε u - f u| < ε := by
  have hδ_pos := pertDelta_pos f hε
  have hδ_le : pertDelta f ε ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hf_bnd := lPolytope_bounds hf u; have hb_bnd := S.baseProfile_bounds u
  have hdiff : pertVec f ε u - f u = pertDelta f ε * (S.baseProfile u - f u) := by
    dsimp [pertVec]; ring
  rw [hdiff, abs_lt]; constructor <;> nlinarith

private lemma pertVec_strictAnti {S : OperationalSetup} {f : S.StateVec} (hf : f ∈ S.lPolytope)
    {ε : ℝ} (hε : 0 < ε) {u v : S.StateIdx} (hss : S.elemsOf u ⊂ S.elemsOf v) :
    pertVec f ε v < pertVec f ε u := by
  have hδ_pos := pertDelta_pos f hε
  have hδ_le : pertDelta f ε ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hf_anti := lPolytope_anti hf hss.1; have hb_anti := S.baseProfile_strictAnti hss
  dsimp [pertVec]; nlinarith

private lemma pertVec_injective {S : OperationalSetup} (f : S.StateVec)
    {ε : ℝ} (hε : 0 < ε) : Function.Injective (pertVec f ε) := by
  intro u v huv
  have hδ_pos := pertDelta_pos f hε
  have hδ_le1 : pertDelta f ε ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_le2 : pertDelta f ε ≤ minPosGap f / 4 := min_le_right _ _
  by_cases hfeq : f u = f v
  · dsimp [pertVec] at huv; rw [hfeq] at huv; exact S.baseProfile_injective (by nlinarith)
  · exfalso
    have hgap := minPosGap_le_of_ne f hfeq
    have hbu := S.baseProfile_bounds u; have hbv := S.baseProfile_bounds v
    have heq :
        (1 - pertDelta f ε) * (f u - f v) =
          pertDelta f ε * (S.baseProfile v - S.baseProfile u) := by
      dsimp [pertVec] at huv; linarith
    have habs := congrArg abs heq
    rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos hδ_pos] at habs
    have hb_diff : |S.baseProfile v - S.baseProfile u| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hgap_pos := minPosGap_pos f
    nlinarith

private noncomputable abbrev prevSet {U : Type*} [Fintype U] (R : U → ℝ) (c : U) : Finset ℝ :=
  insert 0 ((Finset.univ.filter (fun u ↦ R u < R c)).image R)

private noncomputable def prevR {U : Type*} [Fintype U] (R : U → ℝ) (c : U) : ℝ :=
  (prevSet R c).max' (Finset.insert_nonempty 0 _)

private lemma prevR_nonneg {U : Type*} [Fintype U] (R : U → ℝ) (c : U) : 0 ≤ prevR R c :=
  Finset.le_max' (prevSet R c) 0 (Finset.mem_insert_self 0 _)

private lemma prevR_lt {U : Type*} [Fintype U] {R : U → ℝ} (hR_pos : ∀ u, 0 < R u) (c : U) :
    prevR R c < R c := by
  refine (Finset.max'_lt_iff (prevSet R c) (Finset.insert_nonempty 0 _)).2 (fun y hy ↦ ?_)
  simp only [prevSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hy
  rcases hy with rfl | ⟨u, hlt, rfl⟩
  · exact hR_pos c
  · exact hlt

private lemma filter_le_eq_insert_filter_lt {U : Type*} [Fintype U] [DecidableEq U]
    {R : U → ℝ} (hR_inj : Function.Injective R) (u : U) :
    Finset.univ.filter (fun c ↦ R c ≤ R u) =
      insert u (Finset.univ.filter (fun c ↦ R c < R u)) := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun h ↦ (lt_or_eq_of_le h).elim Or.inr (fun heq ↦ Or.inl (hR_inj heq)),
    fun h ↦ h.elim (fun h ↦ h ▸ le_rfl) le_of_lt⟩

private lemma sum_sub_prevR_aux {U : Type*} [Fintype U]
    {R : U → ℝ} (hR_pos : ∀ u, 0 < R u) (hR_inj : Function.Injective R) :
    ∀ (n : ℕ) (u : U),
      (Finset.univ.filter (fun c ↦ R c < R u)).card = n →
        (∑ c : U with R c ≤ R u, (R c - prevR R c)) = R u
  | 0, u, hn => by
    classical
    have hempty : Finset.univ.filter (fun c ↦ R c < R u) = ∅ := Finset.card_eq_zero.1 hn
    have hle_eq : Finset.univ.filter (fun c ↦ R c ≤ R u) = {u} := by
      rw [filter_le_eq_insert_filter_lt hR_inj u, hempty]; rfl
    have hprev : prevR R u = 0 := by
      refine le_antisymm ?_ (prevR_nonneg R u)
      refine (Finset.max'_le_iff (prevSet R u) (Finset.insert_nonempty 0 _)).2 (fun y hy ↦ ?_)
      simp [prevSet, hempty] at hy; linarith
    rw [hle_eq, Finset.sum_singleton, hprev, sub_zero]
  | n + 1, u, hn => by
    classical
    let S_lt := Finset.univ.filter (fun c ↦ R c < R u)
    have hne : S_lt.Nonempty := Finset.card_pos.1 (by dsimp [S_lt]; omega)
    obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image S_lt R hne
    have hlt_vu : R v < R u := (Finset.mem_filter.1 hv_mem).2
    have hle_eq : Finset.univ.filter (fun c ↦ R c ≤ R u) = insert u S_lt :=
      filter_le_eq_insert_filter_lt hR_inj u
    have hu_not_mem : u ∉ S_lt := by simp [S_lt]
    have hS_lt_eq : S_lt = Finset.univ.filter (fun c ↦ R c ≤ R v) := by
      ext c
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hlt ↦ hv_max c (by simp [S_lt, hlt]), fun hle ↦ lt_of_le_of_lt hle hlt_vu⟩
    have hle_v_eq :
        Finset.univ.filter (fun c ↦ R c ≤ R v) =
          insert v (Finset.univ.filter (fun c ↦ R c < R v)) :=
      filter_le_eq_insert_filter_lt hR_inj v
    have hv_not_mem : v ∉ Finset.univ.filter (fun c ↦ R c < R v) := by simp
    have hcard_v : (Finset.univ.filter (fun c ↦ R c < R v)).card = n := by
      have h1 : S_lt.card = n + 1 := hn
      rw [hS_lt_eq, hle_v_eq, Finset.card_insert_of_notMem hv_not_mem] at h1; omega
    have hprev_u : prevR R u = R v := by
      refine le_antisymm ?_ ?_
      · refine (Finset.max'_le_iff (prevSet R u) (Finset.insert_nonempty 0 _)).2 (fun y hy ↦ ?_)
        simp only [prevSet, Finset.mem_insert, Finset.mem_image] at hy
        rcases hy with rfl | ⟨c, hc, rfl⟩
        · exact le_of_lt (hR_pos v)
        · exact hv_max c hc
      · refine Finset.le_max' (prevSet R u) (R v) ?_
        simp only [prevSet, Finset.mem_insert, Finset.mem_image]
        exact Or.inr ⟨v, hv_mem, rfl⟩
    rw [hle_eq, Finset.sum_insert hu_not_mem, hprev_u, hS_lt_eq,
      sum_sub_prevR_aux hR_pos hR_inj n v hcard_v, sub_add_cancel]

private lemma sum_sub_prevR {U : Type*} [Fintype U]
    {R : U → ℝ} (hR_pos : ∀ u, 0 < R u) (hR_inj : Function.Injective R) (u : U) :
    (∑ c : U with R c ≤ R u, (R c - prevR R c)) = R u :=
  sum_sub_prevR_aux hR_pos hR_inj _ u rfl

private noncomputable def pitowskyStateVec {U : Type*} [DecidableEq U] :
    EuclideanSpace ℝ (Option U) :=
  EuclideanSpace.single none 1

private lemma norm_pitowskyStateVec {U : Type*} [Fintype U] [DecidableEq U] :
    ‖(pitowskyStateVec : EuclideanSpace ℝ (Option U))‖ = 1 := by
  have hsq : ‖(pitowskyStateVec : EuclideanSpace ℝ (Option U))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_option]
    simp [pitowskyStateVec]
  nlinarith [norm_nonneg (pitowskyStateVec : EuclideanSpace ℝ (Option U))]

private noncomputable def pitowskyBasisVec {U : Type*} [Fintype U] (R : U → ℝ) (u : U) :
    EuclideanSpace ℝ (Option U) :=
  WithLp.toLp 2 (fun o ↦
    match o with
    | none => 1
    | some c => if R c ≤ R u then Real.sqrt (R c - prevR R c) else 0)

private lemma inner_pitowskyStateVec_pitowskyBasisVec {U : Type*} [Fintype U] [DecidableEq U]
    (R : U → ℝ) (u : U) :
    ⟪(pitowskyStateVec : EuclideanSpace ℝ (Option U)), pitowskyBasisVec R u⟫ = 1 := by
  rw [euclidean_inner_eq, Fintype.sum_option]
  simp [pitowskyStateVec, pitowskyBasisVec]

private lemma inner_pitowskyBasisVec {U : Type*} [Fintype U]
    {R : U → ℝ} (hR_pos : ∀ u, 0 < R u) (hR_inj : Function.Injective R) (u t : U) :
    ⟪pitowskyBasisVec R u, pitowskyBasisVec R t⟫ = 1 + min (R u) (R t) := by
  rw [euclidean_inner_eq, Fintype.sum_option]
  have hnone : pitowskyBasisVec R u none * pitowskyBasisVec R t none = 1 := by
    simp [pitowskyBasisVec]
  have hsome :
      (∑ c : U, pitowskyBasisVec R u (some c) * pitowskyBasisVec R t (some c)) =
        min (R u) (R t) := by
    have hterm :
        ∀ c : U,
          pitowskyBasisVec R u (some c) * pitowskyBasisVec R t (some c) =
            if R c ≤ min (R u) (R t) then R c - prevR R c else 0 := by
      intro c
      change (if R c ≤ R u then Real.sqrt (R c - prevR R c) else 0) *
          (if R c ≤ R t then Real.sqrt (R c - prevR R c) else 0) =
        if R c ≤ min (R u) (R t) then R c - prevR R c else 0
      have hpos : 0 ≤ R c - prevR R c := sub_nonneg.2 (le_of_lt (prevR_lt hR_pos c))
      by_cases hcu : R c ≤ R u <;> by_cases hct : R c ≤ R t
      · simp [hcu, hct, le_min hcu hct, Real.mul_self_sqrt hpos]
      · simp [hcu, hct]
      · simp [hcu, hct]
      · simp [hcu, hct]
    simp_rw [hterm, ← Finset.sum_filter]
    rcases le_total (R u) (R t) with hut | htu
    · simp only [min_eq_left hut]; exact sum_sub_prevR hR_pos hR_inj u
    · simp only [min_eq_right htu]; exact sum_sub_prevR hR_pos hR_inj t
  rw [hnone, hsome]

private lemma linearIndependent_pitowskyBasisVec {U : Type*} [Fintype U]
    {R : U → ℝ} (hR_pos : ∀ u, 0 < R u) (hR_inj : Function.Injective R) :
    ∀ a : U → ℝ, ∑ t : U, a t • pitowskyBasisVec R t = 0 → ∀ t : U, a t = 0 := by
  classical
  intro a hsum t₀
  by_contra ht₀
  let supp := Finset.univ.filter (fun t : U ↦ a t ≠ 0)
  have hne : supp.Nonempty := ⟨t₀, by simp [supp, ht₀]⟩
  obtain ⟨c, hc_mem, hc_max⟩ := Finset.exists_max_image supp R hne
  have hac_ne : a c ≠ 0 := (Finset.mem_filter.1 hc_mem).2
  have hcoord : (∑ t : U, a t • pitowskyBasisVec R t) (some c) = 0 := congr($hsum (some c))
  rw [euclidean_sum_apply] at hcoord
  have hsingle :
      (∑ t : U, (a t • pitowskyBasisVec R t) (some c)) =
        a c * Real.sqrt (R c - prevR R c) := by
    rw [Finset.sum_eq_single c]
    · simp [pitowskyBasisVec]
    · intro t _ htc
      simp only [PiLp.smul_apply, smul_eq_mul, pitowskyBasisVec]
      by_cases hat : a t = 0
      · simp [hat]
      · have ht_supp : t ∈ supp := by simp [supp, hat]
        have hlt : R t < R c := lt_of_le_of_ne (hc_max t ht_supp) (fun h ↦ htc (hR_inj h))
        change a t * (if R c ≤ R t then Real.sqrt (R c - prevR R c) else 0) = 0
        simp [not_le_of_gt hlt]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ c))
  rw [hsingle] at hcoord
  have hsqrt_pos : 0 < Real.sqrt (R c - prevR R c) :=
    Real.sqrt_pos.2 (sub_pos.2 (prevR_lt hR_pos c))
  rcases mul_eq_zero.1 hcoord with h0 | hsqrt0
  · exact hac_ne h0
  · linarith

private lemma mem_span_range_filter_iff {U E : Type*} [Fintype U]
    [AddCommGroup E] [Module ℝ E] (v : U → E) (P : U → Prop) (z : E) :
    z ∈ Submodule.span ℝ { w | ∃ t : U, P t ∧ v t = w } ↔
      ∃ c : U → ℝ, (∀ t : U, ¬ P t → c t = 0) ∧ z = ∑ t : U, c t • v t := by
  classical
  constructor
  · intro hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨t₀, hPt₀, rfl⟩
      refine ⟨fun t ↦ if t = t₀ then 1 else 0, ?_, by simp⟩
      intro t hnot; have hne : t ≠ t₀ := fun h ↦ hnot (h ▸ hPt₀); simp [hne]
    · exact ⟨0, fun _ _ ↦ rfl, by simp⟩
    · rintro x y _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
      exact ⟨fun t ↦ c₁ t + c₂ t, fun t ht ↦ by simp [hc₁ t ht, hc₂ t ht],
        by simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro a x _ ⟨c, hc, rfl⟩
      exact ⟨fun t ↦ a * c t, fun t ht ↦ by simp [hc t ht],
        by simp [mul_smul, ← Finset.smul_sum]⟩
  · rintro ⟨c, hc, rfl⟩
    refine Submodule.sum_mem _ (fun t _ ↦ ?_)
    by_cases hPt : P t
    · exact Submodule.smul_mem _ (c t) (Submodule.subset_span ⟨t, hPt, rfl⟩)
    · rw [hc t hPt, zero_smul]; exact Submodule.zero_mem _

/-- **Section 6, Lemma 8**:
For every operational setup $S$, every vector $\vec{f} \in l(M, S)$, and every precision
$\varepsilon > 0$, there exist a finite dimension $d \in \mathbb{N}$, a unit vector
$\Psi \in \mathbb{R}^d$ ($\|\Psi\| = 1$), and closed subspaces $E_x \subseteq \mathbb{R}^d$
($x \in I^M$) such that:
1. $|\mathrm{tr}(P_\Psi E_x) - f_x| < \varepsilon$ for every outcome $x \in I^M$ (equation (67)),
   and
2. $|\mathrm{tr}(P_\Psi E_{\bigwedge_{x \in s} E_x}) - f_s| < \varepsilon$ for every possible
   outcome conjunction $s \in S$ (equation (68)). -/
theorem exists_hilbert_approx_of_mem_lPolytope {S : OperationalSetup}
    {f : S.StateVec} (hf : f ∈ S.lPolytope) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (Ψ : EuclideanSpace ℝ (Fin d))
      (E : S.OutcomeIdx → Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      ‖Ψ‖ = 1 ∧
      (∀ x : S.OutcomeIdx,
        |quantumTrace Ψ (subspaceProjOp (E x)) - f (Sum.inl x)| < ε) ∧
      (∀ s : S.possibleOutcomeConj,
        |quantumTrace Ψ (subspaceProjOp (⨅ x ∈ s.1, E x)) - f (Sum.inr s)| < ε) := by
  let g : S.StateIdx → ℝ := pertVec f ε
  have hg_bnd : ∀ u : S.StateIdx, 0 < g u ∧ g u < 1 := pertVec_bounds hf hε
  have hg_approx : ∀ u : S.StateIdx, |g u - f u| < ε := pertVec_approx hf hε
  have hg_anti : ∀ {u v : S.StateIdx}, S.elemsOf u ⊂ S.elemsOf v → g v < g u :=
    fun hss ↦ pertVec_strictAnti hf hε hss
  have hg_inj : Function.Injective g := pertVec_injective f hε
  let R : S.StateIdx → ℝ := fun u ↦ 1 / g u - 1
  have hR_pos : ∀ u : S.StateIdx, 0 < R u := fun u ↦ by
    have h1 : 1 < 1 / g u := (one_lt_div (hg_bnd u).1).2 (hg_bnd u).2
    dsimp [R]; linarith
  have hR_mul : ∀ u : S.StateIdx, g u * (1 + R u) = 1 := fun u ↦ by
    have hne : g u ≠ 0 := (hg_bnd u).1.ne'; dsimp [R]; field_simp [hne]; ring
  have hR_inj : Function.Injective R := fun u v huv ↦ by
    dsimp [R] at huv
    have hdiv : (g u)⁻¹ = (g v)⁻¹ := by
      simpa [one_div] using (by linarith : 1 / g u = 1 / g v)
    exact hg_inj (inv_inj.1 hdiv)
  have hR_mono : ∀ {u v : S.StateIdx}, S.elemsOf u ⊆ S.elemsOf v → R u ≤ R v := by
    intro u v hsub
    rcases eq_or_ssubset_of_subset hsub with heq | hss
    · rw [S.elemsOf_injective heq]
    · have hdiv : 1 / g u < 1 / g v := one_div_lt_one_div_of_lt (hg_bnd v).1 (hg_anti hss)
      dsimp [R]; linarith
  let Ψ₀ : EuclideanSpace ℝ (Option S.StateIdx) := pitowskyStateVec
  let v₀ : S.StateIdx → EuclideanSpace ℝ (Option S.StateIdx) := pitowskyBasisVec R
  let K₀ : S.StateIdx → Submodule ℝ (EuclideanSpace ℝ (Option S.StateIdx)) :=
    fun u ↦ Submodule.span ℝ { w | ∃ t : S.StateIdx, S.elemsOf u ⊆ S.elemsOf t ∧ v₀ t = w }
  let E₀ : S.OutcomeIdx → Submodule ℝ (EuclideanSpace ℝ (Option S.StateIdx)) :=
    fun x ↦ K₀ (Sum.inl x)
  have htrace_K₀ : ∀ u : S.StateIdx, quantumTrace Ψ₀ (subspaceProjOp (K₀ u)) = g u := by
    intro u
    let q : EuclideanSpace ℝ (Option S.StateIdx) := g u • v₀ u
    have hq_mem : q ∈ K₀ u :=
      Submodule.smul_mem _ (g u) (Submodule.subset_span ⟨u, Finset.Subset.refl _, rfl⟩)
    have hq_orth : ∀ w ∈ K₀ u, ⟪Ψ₀ - q, w⟫ = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨t, hsub, rfl⟩
        rw [inner_sub_left, inner_pitowskyStateVec_pitowskyBasisVec, real_inner_smul_left,
          inner_pitowskyBasisVec hR_pos hR_inj u t, min_eq_left (hR_mono hsub), hR_mul u, sub_self]
      · simp
      · intro w₁ w₂ _ _ hw₁ hw₂; rw [inner_add_right, hw₁, hw₂, add_zero]
      · intro a w₁ _ hw₁; rw [real_inner_smul_right, hw₁, mul_zero]
    rw [quantumTrace_subspaceProjOp_eq_inner,
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero hq_mem hq_orth]
    dsimp [q]; rw [real_inner_smul_right, inner_pitowskyStateVec_pitowskyBasisVec, mul_one]
  have hinf_E₀ : ∀ s : S.possibleOutcomeConj, (⨅ x ∈ s.1, E₀ x) = K₀ (Sum.inr s) := by
    intro s
    refine le_antisymm ?_ ?_
    · intro z hz
      have hmem_iInf : ∀ x ∈ s.1, z ∈ E₀ x := by simpa only [Submodule.mem_iInf] using hz
      have hs_card : 2 ≤ s.1.card := (mem_possibleOutcomeConj.1 s.2).1
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < s.1.card)
      have hz_x₀ : z ∈ E₀ x₀ := hmem_iInf x₀ hx₀
      dsimp [E₀, K₀] at hz_x₀
      rcases (mem_span_range_filter_iff v₀
        (fun t ↦ S.elemsOf (Sum.inl x₀) ⊆ S.elemsOf t) z).1 hz_x₀ with ⟨c₀, hc₀, hz_eq⟩
      rw [mem_span_range_filter_iff]
      refine ⟨c₀, ?_, hz_eq⟩
      intro t hnot_sub
      simp only [elemsOf_inr] at hnot_sub
      obtain ⟨x, hxs, hxt⟩ := Finset.not_subset.1 hnot_sub
      have hz_x : z ∈ E₀ x := hmem_iInf x hxs
      dsimp [E₀, K₀] at hz_x
      rcases (mem_span_range_filter_iff v₀
        (fun t' ↦ S.elemsOf (Sum.inl x) ⊆ S.elemsOf t') z).1 hz_x with ⟨cx, hcx, hzx_eq⟩
      have hdiff : ∑ t' : S.StateIdx, (c₀ t' - cx t') • v₀ t' = 0 := by
        simp [sub_smul, Finset.sum_sub_distrib, ← hz_eq, ← hzx_eq]
      have heq_t : c₀ t - cx t = 0 :=
        linearIndependent_pitowskyBasisVec hR_pos hR_inj (fun t' ↦ c₀ t' - cx t') hdiff t
      have hcx_t : cx t = 0 := hcx t (by simp [hxt])
      linarith
    · refine le_iInf₂ (fun x hxs ↦ Submodule.span_mono ?_)
      rintro _ ⟨t, hsub, rfl⟩
      exact ⟨t, by simpa only [elemsOf_inl, Finset.singleton_subset_iff] using hsub hxs, rfl⟩
  let d := Fintype.card (Option S.StateIdx)
  let iso : EuclideanSpace ℝ (Option S.StateIdx) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (Option S.StateIdx))
  let Ψ : EuclideanSpace ℝ (Fin d) := iso Ψ₀
  let E : S.OutcomeIdx → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun x ↦ (E₀ x).map (iso.toLinearEquiv : _ →ₗ[ℝ] _)
  have htrace_map :
      ∀ K : Submodule ℝ (EuclideanSpace ℝ (Option S.StateIdx)),
        quantumTrace Ψ (subspaceProjOp (K.map (iso.toLinearEquiv : _ →ₗ[ℝ] _))) =
          quantumTrace Ψ₀ (subspaceProjOp K) := fun K ↦ by
    rw [quantumTrace_subspaceProjOp, quantumTrace_subspaceProjOp,
      Submodule.starProjection_map_apply iso K Ψ]
    dsimp [Ψ]; rw [iso.symm_apply_apply, iso.norm_map]
  have hinf_map :
      ∀ s : S.possibleOutcomeConj,
        (⨅ x ∈ s.1, E x) = (⨅ x ∈ s.1, E₀ x).map (iso.toLinearEquiv : _ →ₗ[ℝ] _) := fun s ↦ by
    have hmem_map :
        ∀ (K : Submodule ℝ (EuclideanSpace ℝ (Option S.StateIdx)))
          (y : EuclideanSpace ℝ (Fin d)),
          y ∈ K.map (iso.toLinearEquiv : _ →ₗ[ℝ] _) ↔ iso.symm y ∈ K := fun K y ↦ by
      rw [Submodule.mem_map]
      exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz,
        fun hy ↦ ⟨iso.symm y, hy, iso.apply_symm_apply y⟩⟩
    ext y; simp only [E, Submodule.mem_iInf, hmem_map]
  refine ⟨d, Ψ, E, ?_, ?_, ?_⟩
  · dsimp [Ψ]; rw [iso.norm_map]; exact norm_pitowskyStateVec
  · intro x; rw [htrace_map (E₀ x), htrace_K₀ (Sum.inl x)]; exact hg_approx (Sum.inl x)
  · intro s
    rw [hinf_map s, htrace_map (⨅ x ∈ s.1, E₀ x), hinf_E₀ s, htrace_K₀ (Sum.inr s)]
    exact hg_approx (Sum.inr s)

end OperationalSetup

end Papers.arxiv_2309_01928
