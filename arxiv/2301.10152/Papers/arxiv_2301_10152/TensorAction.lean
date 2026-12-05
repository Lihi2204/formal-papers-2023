module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "How Jellyfish
   Characterise Alternating Group Equivariant Neural Networks", arXiv:2301.10152 (v1),
   https://arxiv.org/abs/2301.10152. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic
public import TauCeti.RepresentationTheory.Tensor.Power

/-!
# Tensor Power Representations of $S_n$ and $A_n$ and Equivariant Neural Networks

This module formalizes the foundational representations and neural-network definitions from
Sections 2–4 of Pearce-Crump, *How Jellyfish Characterise Alternating Group Equivariant Neural
Networks* (`arXiv:2301.10152v1`).

## Main declarations

* `Papers.arxiv_2301_10152.permVecRep`: the permutation representation of $S_n$ on $\mathbb{R}^n$.
* `Papers.arxiv_2301_10152.tensorPowerSnRep`: the tensor-power representation $\rho_k$ of $S_n$.
* `Papers.arxiv_2301_10152.tensorPowerAnRep`: the restricted representation $\rho_k$ of $A_n$.
* `Papers.arxiv_2301_10152.IsGroupEquivariant`, `Papers.arxiv_2301_10152.IsGroupInvariant`:
  $G$-equivariance and $G$-invariance for maps between representations.
* `Papers.arxiv_2301_10152.EquivariantLayer`, `Papers.arxiv_2301_10152.EquivariantNetwork`:
  $L$-layer $G$-equivariant neural networks and composition equivariance.
* `Papers.arxiv_2301_10152.toMatrix_subgroup_intertwining_iff`: matrix-entry characterization
  of linear equivariant maps between tensor-power spaces in the standard basis.

## Source correspondence

Source file: `jellyfish.tex` (`arXiv:2301.10152v1`):
* Section 2–3: `permVecRep`,
  `tensorPowerSnRep`, `tensorPowerAnRep`, `tensorPowerSnRep_tensorPowerBasis`,
  `tensorPowerAnRep_tensorPowerBasis`.
* Section 4: `IsGroupEquivariant`, `IsGroupInvariant`,
  `EquivariantLayer`, `EquivariantLayer.ofPointwiseActivation`,
  `isGroupEquivariant_pointwise_of_basis_perm`, `EquivariantNetwork`,
  `EquivariantNetwork.isGroupEquivariant`, `EquivariantNetwork.isGroupInvariant_of_trivial_output`.
* Section 5.2:
  `toMatrix_subgroup_intertwining_iff`, `toMatrix_snIntertwining_iff`,
  `toMatrix_anIntertwining_iff`.

## Formalization Notes

None in Sections 2–4.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2301_10152

/-! ### Permutation action on $\mathbb{R}^n$ and tensor powers $(\mathbb{R}^n)^{\otimes k}$ -/

/-- The left permutation representation of $S_n = \mathrm{Perm}(\mathrm{Fin}\, n)$ on
$\mathbb{R}^n = \mathrm{Fin}\, n \to \mathbb{R}$, sending a standard basis vector $e_a$ to
$e_{\sigma(a)}$. -/
noncomputable def permVecRep (n : ℕ) : Representation ℝ (Equiv.Perm (Fin n)) (Fin n → ℝ) where
  toFun σ := (LinearEquiv.piCongrLeft' ℝ (fun _ : Fin n ↦ ℝ) σ).toLinearMap
  map_one' := by
    ext v i
    simp [LinearEquiv.piCongrLeft'_apply, Equiv.Perm.one_def]
  map_mul' σ τ := by
    ext v i
    simp [LinearEquiv.piCongrLeft'_apply, Equiv.Perm.mul_def]

/-- Defining equation for `permVecRep`. -/
theorem permVecRep_def (n : ℕ) :
    permVecRep n =
      { toFun := fun σ ↦ (LinearEquiv.piCongrLeft' ℝ (fun _ : Fin n ↦ ℝ) σ).toLinearMap
        map_one' := by
          ext v i
          simp [LinearEquiv.piCongrLeft'_apply, Equiv.Perm.one_def]
        map_mul' := fun σ τ ↦ by
          ext v i
          simp [LinearEquiv.piCongrLeft'_apply, Equiv.Perm.mul_def] } :=
  rfl

/-- Evaluation of `permVecRep n σ` on a vector `v : Fin n → ℝ` at coordinate `i`. -/
@[simp]
theorem permVecRep_apply_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    permVecRep n σ v i = v (σ.symm i) :=
  rfl

/-- On standard basis vectors $e_a = \mathrm{Pi.single}\, a\, 1$, `permVecRep n σ` acts by
$\sigma \cdot e_a = e_{\sigma(a)}$. -/
@[simp]
theorem permVecRep_single (n : ℕ) (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    permVecRep n σ (Pi.single a (1 : ℝ)) = Pi.single (σ a) (1 : ℝ) := by
  ext i
  rw [permVecRep_apply_apply]
  by_cases hi : i = σ a
  · subst hi
    simp
  · have hsymm : σ.symm i ≠ a := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
    simp [hi, hsymm]

/-- The diagonal representation $\rho_k$ of $S_n$ on $(\mathbb{R}^n)^{\otimes k}$. -/
noncomputable def tensorPowerSnRep (n k : ℕ) :
    Representation ℝ (Equiv.Perm (Fin n)) (⨂[ℝ]^k (Fin n → ℝ)) :=
  (permVecRep n).tensorPower k

/-- Defining equation for `tensorPowerSnRep`. -/
theorem tensorPowerSnRep_def (n k : ℕ) :
    tensorPowerSnRep n k = (permVecRep n).tensorPower k :=
  rfl

/-- The diagonal representation $\rho_k$ of $A_n = \mathrm{alternatingGroup}(\mathrm{Fin}\, n)$ on
$(\mathbb{R}^n)^{\otimes k}$, obtained by restricting `tensorPowerSnRep n k` to $A_n$. -/
noncomputable def tensorPowerAnRep (n k : ℕ) :
    Representation ℝ (alternatingGroup (Fin n)) (⨂[ℝ]^k (Fin n → ℝ)) :=
  (tensorPowerSnRep n k).comp (alternatingGroup (Fin n)).subtype

/-- Defining equation for `tensorPowerAnRep`. -/
theorem tensorPowerAnRep_def (n k : ℕ) :
    tensorPowerAnRep n k = (tensorPowerSnRep n k).comp (alternatingGroup (Fin n)).subtype :=
  rfl

/-- Evaluation of `tensorPowerAnRep n k g` agrees with `tensorPowerSnRep n k (g : Perm (Fin n))`. -/
@[simp]
theorem tensorPowerAnRep_apply (n k : ℕ) (g : alternatingGroup (Fin n)) :
    tensorPowerAnRep n k g = tensorPowerSnRep n k (g : Equiv.Perm (Fin n)) :=
  rfl

/-- Action of $\sigma \in S_n$ on a standard basis element $e_I$ of $(\mathbb{R}^n)^{\otimes k}$:
$\rho_k(\sigma)(e_I) = e_{\sigma \circ I}$. -/
theorem tensorPowerSnRep_tensorPowerBasis (n k : ℕ) (σ : Equiv.Perm (Fin n))
    (I : Fin k → Fin n) :
    tensorPowerSnRep n k σ (TauCeti.tensorPowerBasis ℝ n k I) =
      TauCeti.tensorPowerBasis ℝ n k (σ ∘ I) := by
  rw [tensorPowerSnRep_def, Representation.tensorPower_apply, TauCeti.tensorPowerBasis_apply,
    TauCeti.tensorPowerBasis_apply, PiTensorProduct.map_tprod]
  congr 1
  funext x
  exact permVecRep_single n σ (I x)

/-- Action of $g \in A_n$ on a standard basis element $e_I$ of $(\mathbb{R}^n)^{\otimes k}$:
$\rho_k(g)(e_I) = e_{g \circ I}$. -/
theorem tensorPowerAnRep_tensorPowerBasis (n k : ℕ) (g : alternatingGroup (Fin n))
    (I : Fin k → Fin n) :
    tensorPowerAnRep n k g (TauCeti.tensorPowerBasis ℝ n k I) =
      TauCeti.tensorPowerBasis ℝ n k ((g : Equiv.Perm (Fin n)) ∘ I) := by
  rw [tensorPowerAnRep_apply, tensorPowerSnRep_tensorPowerBasis]

/-! ### Group equivariance, invariance, and $L$-layer equivariant neural networks -/

section EquivariantNetworks

variable {R : Type*} {G : Type*} {V : Type*} {W : Type*}
  [Semiring R] [Monoid G] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- A (not necessarily linear) map $\phi : V \to W$ between representations $(V, \rho_V)$ and
$(W, \rho_W)$ of $G$ is **$G$-equivariant** if $\phi(\rho_V(g)(v)) = \rho_W(g)(\phi(v))$ for all
$g \in G$ and $v \in V$. -/
def IsGroupEquivariant (ρV : Representation R G V) (ρW : Representation R G W)
    (φ : V → W) : Prop :=
  ∀ (g : G) (v : V), φ (ρV g v) = ρW g (φ v)

/-- Unfolding lemma for `IsGroupEquivariant`. -/
@[simp]
theorem isGroupEquivariant_iff (ρV : Representation R G V) (ρW : Representation R G W)
    (φ : V → W) :
    IsGroupEquivariant ρV ρW φ ↔ ∀ (g : G) (v : V), φ (ρV g v) = ρW g (φ v) :=
  Iff.rfl

/-- A map $\phi : V \to R$ is **$G$-invariant** if it is $G$-equivariant with respect to the
$1$-dimensional trivial representation on $R$. -/
def IsGroupInvariant (ρV : Representation R G V) (φ : V → R) : Prop :=
  IsGroupEquivariant ρV (Representation.trivial R G R) φ

/-- A map $\phi : V \to R$ is $G$-invariant iff $\phi(\rho_V(g)(v)) = \phi(v)$ for all $g, v$. -/
@[simp]
theorem isGroupInvariant_iff (ρV : Representation R G V) (φ : V → R) :
    IsGroupInvariant ρV φ ↔ ∀ (g : G) (v : V), φ (ρV g v) = φ v :=
  Iff.rfl

/-- Every linear intertwining map is $G$-equivariant. -/
theorem intertwiningMap_isGroupEquivariant
    {ρV : Representation R G V} {ρW : Representation R G W}
    (f : Representation.IntertwiningMap ρV ρW) :
    IsGroupEquivariant ρV ρW f :=
  fun g v ↦ LinearMap.congr_fun (f.isIntertwining' g) v

/-- The composition of two $G$-equivariant maps is $G$-equivariant. -/
theorem IsGroupEquivariant.comp {U : Type*} [AddCommMonoid U] [Module R U]
    {ρU : Representation R G U} {ρV : Representation R G V} {ρW : Representation R G W}
    {ψ : V → W} {φ : U → V}
    (hψ : IsGroupEquivariant ρV ρW ψ) (hφ : IsGroupEquivariant ρU ρV φ) :
    IsGroupEquivariant ρU ρW (ψ ∘ φ) :=
  fun g u ↦ by simp [hφ g u, hψ g (φ u)]

/-- The identity map is $G$-equivariant. -/
theorem isGroupEquivariant_id (ρV : Representation R G V) :
    IsGroupEquivariant ρV ρV id :=
  fun _ _ ↦ rfl

/-- A single $G$-equivariant neural network layer $f_l = \sigma_l \circ \phi_l : V \to W$,
consisting of a learnable linear $G$-equivariant map $\phi_l \in \mathrm{Hom}_G(V, W)$ followed
by a fixed $G$-equivariant activation map $\sigma_l : W \to W$. -/
structure EquivariantLayer (ρV : Representation R G V) (ρW : Representation R G W) where
  /-- The learnable linear $G$-equivariant transformation $\phi_l$. -/
  linear : Representation.IntertwiningMap ρV ρW
  /-- The fixed activation map $\sigma_l$. -/
  activation : W → W
  /-- The activation map $\sigma_l$ is $G$-equivariant. -/
  activation_equivariant : IsGroupEquivariant ρW ρW activation

/-- Evaluation of an `EquivariantLayer` as the composition $\sigma_l \circ \phi_l$. -/
def EquivariantLayer.eval {ρV : Representation R G V} {ρW : Representation R G W}
    (layer : EquivariantLayer ρV ρW) (v : V) : W :=
  layer.activation (layer.linear v)

/-- Defining equation for `EquivariantLayer.eval`. -/
theorem EquivariantLayer.eval_def {ρV : Representation R G V} {ρW : Representation R G W}
    (layer : EquivariantLayer ρV ρW) (v : V) :
    layer.eval v = layer.activation (layer.linear v) :=
  rfl

/-- Every `EquivariantLayer` is $G$-equivariant. -/
theorem EquivariantLayer.isGroupEquivariant {ρV : Representation R G V}
    {ρW : Representation R G W} (layer : EquivariantLayer ρV ρW) :
    IsGroupEquivariant ρV ρW layer.eval :=
  layer.activation_equivariant.comp (intertwiningMap_isGroupEquivariant layer.linear)

/-- Any coordinatewise activation $\sum_i \psi(w_i)\, b_i$ with respect to a finite basis
$b : \mathrm{Basis}\,\iota\,R\,W$ permuted by the representation $\rho_W$ is $G$-equivariant. -/
theorem isGroupEquivariant_pointwise_of_basis_perm
    {ρW : Representation R G W} {ι : Type*} [Fintype ι] (b : Module.Basis ι R W)
    (act : G → Equiv.Perm ι) (hact : ∀ (g : G) (i : ι), ρW g (b i) = b (act g i))
    (ψ : R → R) :
    IsGroupEquivariant ρW ρW (fun w ↦ ∑ i : ι, ψ (b.repr w i) • b i) := by
  intro g w
  have hrepr : ∀ i : ι, b.repr (ρW g w) (act g i) = b.repr w i := by
    intro i
    change (Finsupp.lapply (act g i) : (ι →₀ R) →ₗ[R] R) (b.repr (ρW g w)) = b.repr w i
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, hact, Module.Basis.repr_self, Finsupp.lapply_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have hne' : act g j ≠ act g i := fun h ↦ hne ((act g).injective h)
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  calc
    ∑ j : ι, ψ (b.repr (ρW g w) j) • b j
        = ∑ i : ι, ψ (b.repr (ρW g w) (act g i)) • b (act g i) :=
          (Fintype.sum_equiv (act g) _ _ (fun _ ↦ rfl)).symm
    _ = ∑ i : ι, ψ (b.repr w i) • ρW g (b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hrepr i, hact g i]
    _ = ρW g (∑ i : ι, ψ (b.repr w i) • b i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul]

/-- Constructs a $G$-equivariant layer from a linear $G$-intertwining map and a coordinatewise
activation $\psi : R \to R$ in a finite basis permuted by $\rho_W$. -/
noncomputable def EquivariantLayer.ofPointwiseActivation
    {ρV : Representation R G V} {ρW : Representation R G W}
    {ι : Type*} [Fintype ι] (b : Module.Basis ι R W)
    (act : G → Equiv.Perm ι) (hact : ∀ (g : G) (i : ι), ρW g (b i) = b (act g i))
    (linear : Representation.IntertwiningMap ρV ρW) (ψ : R → R) :
    EquivariantLayer ρV ρW where
  linear := linear
  activation w := ∑ i : ι, ψ (b.repr w i) • b i
  activation_equivariant := isGroupEquivariant_pointwise_of_basis_perm b act hact ψ

end EquivariantNetworks

section NetworkList

universe u v

variable {R : Type u} {G : Type v} [Semiring R] [Monoid G]

/-- An $L$-layer $G$-equivariant neural network built inductively by composing $G$-equivariant
layers $f_L \circ \dots \circ f_1$ across representations in a fixed universe `u`. -/
inductive EquivariantNetwork :
    {V W : Type u} → [AddCommMonoid V] → [Module R V] → [AddCommMonoid W] → [Module R W] →
    Representation R G V → Representation R G W → Type (max u v + 1)
  | nil {V : Type u} [AddCommMonoid V] [Module R V] (ρV : Representation R G V) :
      EquivariantNetwork ρV ρV
  | cons {U V W : Type u} [AddCommMonoid U] [Module R U] [AddCommMonoid V] [Module R V]
      [AddCommMonoid W] [Module R W]
      {ρU : Representation R G U} {ρV : Representation R G V} {ρW : Representation R G W}
      (layer : EquivariantLayer ρV ρW) (rest : EquivariantNetwork ρU ρV) :
      EquivariantNetwork ρU ρW

/-- Forward evaluation of an `EquivariantNetwork`. -/
def EquivariantNetwork.eval :
    {V W : Type u} → [AddCommMonoid V] → [Module R V] → [AddCommMonoid W] → [Module R W] →
    {ρV : Representation R G V} → {ρW : Representation R G W} →
    EquivariantNetwork ρV ρW → V → W
  | _, _, _, _, _, _, _, _, EquivariantNetwork.nil _, v => v
  | _, _, _, _, _, _, _, _, EquivariantNetwork.cons layer rest, v => layer.eval (rest.eval v)

/-- Evaluating an empty `EquivariantNetwork` is the identity. -/
@[simp]
theorem EquivariantNetwork.eval_nil {V : Type u} [AddCommMonoid V] [Module R V]
    (ρV : Representation R G V) (v : V) :
    (EquivariantNetwork.nil ρV).eval v = v := by
  simp only [EquivariantNetwork.eval]

/-- Evaluating a non-empty `EquivariantNetwork` applies the outer layer after the tail. -/
@[simp]
theorem EquivariantNetwork.eval_cons {U V W : Type u} [AddCommMonoid U] [Module R U]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    {ρU : Representation R G U} {ρV : Representation R G V} {ρW : Representation R G W}
    (layer : EquivariantLayer ρV ρW) (rest : EquivariantNetwork ρU ρV) (u : U) :
    (EquivariantNetwork.cons layer rest).eval u = layer.eval (rest.eval u) := by
  simp only [EquivariantNetwork.eval]

/-- Every $L$-layer `EquivariantNetwork` is $G$-equivariant (Remark 4.4). -/
theorem EquivariantNetwork.isGroupEquivariant :
    {V W : Type u} → [AddCommMonoid V] → [Module R V] → [AddCommMonoid W] → [Module R W] →
    {ρV : Representation R G V} → {ρW : Representation R G W} →
    (net : EquivariantNetwork ρV ρW) → IsGroupEquivariant ρV ρW net.eval
  | _, _, _, _, _, _, _, _, EquivariantNetwork.nil _ => fun _ _ ↦ by simp
  | _, _, _, _, _, _, _, _, EquivariantNetwork.cons layer rest => fun g u ↦ by
      simp [rest.isGroupEquivariant g u, layer.isGroupEquivariant g]

/-- If the output representation of an `EquivariantNetwork` is the $1$-dimensional trivial
representation on $R$, then the network is $G$-invariant (Remark 4.5). -/
theorem EquivariantNetwork.isGroupInvariant_of_trivial_output
    {V : Type u} [AddCommMonoid V] [Module R V] {ρV : Representation R G V}
    (net : EquivariantNetwork ρV (Representation.trivial R G R)) :
    IsGroupInvariant ρV net.eval :=
  net.isGroupEquivariant

end NetworkList

/-! ### Matrix coordinate characterization of equivariance in the standard basis -/

/-- Coordinates of $\rho_l(\sigma)(x)$ in the standard basis of $(\mathbb{R}^n)^{\otimes l}$
are given by precomposing the multi-index with $\sigma^{-1}$. -/
@[simp]
theorem repr_tensorPowerSnRep_apply (n l : ℕ) (σ : Equiv.Perm (Fin n))
    (x : ⨂[ℝ]^l (Fin n → ℝ)) (I : Fin l → Fin n) :
    (TauCeti.tensorPowerBasis ℝ n l).repr (tensorPowerSnRep n l σ x) I =
      (TauCeti.tensorPowerBasis ℝ n l).repr x (σ.symm ∘ I) := by
  change (Finsupp.lapply I : ((Fin l → Fin n) →₀ ℝ) →ₗ[ℝ] ℝ)
    ((TauCeti.tensorPowerBasis ℝ n l).repr (tensorPowerSnRep n l σ x)) = _
  conv_lhs => rw [← (TauCeti.tensorPowerBasis ℝ n l).sum_repr x]
  simp only [map_sum, map_smul, tensorPowerSnRep_tensorPowerBasis, Module.Basis.repr_self,
    Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (σ.symm ∘ I)]
  · have hcomp : σ ∘ (σ.symm ∘ I) = I := by
      funext a
      simp
    simp [hcomp]
  · intro I' _ hne
    have hcomp : σ ∘ I' ≠ I := by
      intro h
      apply hne
      funext a
      have ha : σ (I' a) = I a := congr_fun h a
      calc
        I' a = σ.symm (σ (I' a)) := (Equiv.symm_apply_apply σ (I' a)).symm
        _ = (σ.symm ∘ I) a := by simp [ha]
    simp [hcomp]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- For a subgroup $G \le S_n$, a linear map $f : (\mathbb{R}^n)^{\otimes k} \to
(\mathbb{R}^n)^{\otimes l}$ is $G$-equivariant if and only if its matrix $M$ in the standard
tensor-power bases satisfies $M_{\sigma \circ I,\, \sigma \circ J} = M_{I, J}$ for all
$\sigma \in G$, $I \in [n]^l$, and $J \in [n]^k$. -/
theorem toMatrix_subgroup_intertwining_iff (n k l : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (f : (⨂[ℝ]^k (Fin n → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (Fin n → ℝ))) :
    (∀ g : G,
      f ∘ₗ tensorPowerSnRep n k (g : Equiv.Perm (Fin n)) =
        tensorPowerSnRep n l (g : Equiv.Perm (Fin n)) ∘ₗ f) ↔
    ∀ (g : G) (I : Fin l → Fin n) (J : Fin k → Fin n),
      LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l) f
          ((g : Equiv.Perm (Fin n)) ∘ I) ((g : Equiv.Perm (Fin n)) ∘ J) =
        LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l) f
          I J := by
  constructor
  · intro hf g I J
    have h1 :
        f (tensorPowerSnRep n k (g : Equiv.Perm (Fin n)) (TauCeti.tensorPowerBasis ℝ n k J)) =
          tensorPowerSnRep n l (g : Equiv.Perm (Fin n)) (f (TauCeti.tensorPowerBasis ℝ n k J)) :=
      LinearMap.congr_fun (hf g) (TauCeti.tensorPowerBasis ℝ n k J)
    rw [tensorPowerSnRep_tensorPowerBasis] at h1
    simp only [LinearMap.toMatrix_apply, h1, repr_tensorPowerSnRep_apply]
    congr 1
    funext a
    simp
  · intro hM g
    apply (TauCeti.tensorPowerBasis ℝ n k).ext
    intro J
    apply (TauCeti.tensorPowerBasis ℝ n l).repr.injective
    ext I'
    obtain ⟨I, rfl⟩ : ∃ I, (g : Equiv.Perm (Fin n)) ∘ I = I' :=
      ⟨(g : Equiv.Perm (Fin n)).symm ∘ I', by funext a; simp⟩
    have h1 := hM g I J
    simp only [LinearMap.toMatrix_apply] at h1
    simp only [LinearMap.comp_apply, tensorPowerSnRep_tensorPowerBasis,
      repr_tensorPowerSnRep_apply]
    have hcomp : (g : Equiv.Perm (Fin n)).symm ∘ ((g : Equiv.Perm (Fin n)) ∘ I) = I := by
      funext a
      simp
    rw [hcomp]
    exact h1

/-- Specialization of `toMatrix_subgroup_intertwining_iff` to $S_n$. -/
theorem toMatrix_snIntertwining_iff (n k l : ℕ)
    (f : (⨂[ℝ]^k (Fin n → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (Fin n → ℝ))) :
    (∀ σ : Equiv.Perm (Fin n),
      f ∘ₗ tensorPowerSnRep n k σ = tensorPowerSnRep n l σ ∘ₗ f) ↔
    ∀ (σ : Equiv.Perm (Fin n)) (I : Fin l → Fin n) (J : Fin k → Fin n),
      LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l) f
          (σ ∘ I) (σ ∘ J) =
        LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l) f
          I J := by
  have h := toMatrix_subgroup_intertwining_iff n k l ⊤ f
  simpa using h

/-- Specialization of `toMatrix_subgroup_intertwining_iff` to $A_n$. -/
theorem toMatrix_anIntertwining_iff (n k l : ℕ)
    (f : (⨂[ℝ]^k (Fin n → ℝ)) →ₗ[ℝ] (⨂[ℝ]^l (Fin n → ℝ))) :
    (∀ g : alternatingGroup (Fin n),
      f ∘ₗ tensorPowerAnRep n k g = tensorPowerAnRep n l g ∘ₗ f) ↔
    ∀ (g : alternatingGroup (Fin n)) (I : Fin l → Fin n) (J : Fin k → Fin n),
      LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l) f
          ((g : Equiv.Perm (Fin n)) ∘ I) ((g : Equiv.Perm (Fin n)) ∘ J) =
        LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l) f
          I J :=
  toMatrix_subgroup_intertwining_iff n k l (alternatingGroup (Fin n)) f

end Papers.arxiv_2301_10152
