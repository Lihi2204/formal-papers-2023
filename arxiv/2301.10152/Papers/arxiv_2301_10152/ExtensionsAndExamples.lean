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

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
public import Papers.arxiv_2301_10152.JellyfishBasis

/-!
# Extensions (Features, Biases, Local Symmetries) and Worked Examples

This module formalizes Sections 7 and 9 and Appendix A of Pearce-Crump, *How Jellyfish
Characterise Alternating Group Equivariant Neural Networks* (`arXiv:2301.10152v1`):

## Main declarations

* **Section 7.1 (Features)**:
  * `Papers.arxiv_2301_10152.featureAnRep`: the representation of $A_n$ on
    $(\mathbb{R}^n)^{\otimes k} \otimes \mathbb{R}^{d_k}$ acting via $\rho_k$ on the tensor power
    and trivially on the feature space $\mathbb{R}^{d_k}$.
  * `Papers.arxiv_2301_10152.anFeatureIntertwiningBasis`,
    `Papers.arxiv_2301_10152.finrank_anFeatureIntertwiningMap`:
    the standard basis $\{X_{\pi, i, j}\} \cup \{X_{\pi, i, j}^+, X_{\pi, i, j}^-\}$ of
    $\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k} \otimes \mathbb{R}^{d_k},
    (\mathbb{R}^n)^{\otimes l} \otimes \mathbb{R}^{d_l})$ for $2 \le n$, of dimension
    $d_l \cdot d_k \cdot \dim \mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k},
    (\mathbb{R}^n)^{\otimes l})$ (equation (33)).
* **Section 7.2 (Biases)**:
  * `Papers.arxiv_2301_10152.anBiasEquivHomZero`,
    `Papers.arxiv_2301_10152.finrank_anBiasSubmodule`:
    equivalence between $A_n$-equivariant bias terms $c \in (\mathbb{R}^n)^{\otimes l}$ and
    $\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes 0}, (\mathbb{R}^n)^{\otimes l})$, giving
    dimension `anHomDimension (l + 0) n` for $2 \le n$ (equations (36)–(37)).
* **Section 9 (Local symmetries)**:
  * `Papers.arxiv_2301_10152.externalTensorPowerAnRep`,
    `Papers.arxiv_2301_10152.externalTensorIntertwiningEquiv`,
    `Papers.arxiv_2301_10152.externalAnIntertwiningBasis`,
    `Papers.arxiv_2301_10152.finrank_externalAnIntertwiningMap`:
    isomorphism $\mathrm{Hom}_{A_{n_1} \times \dots \times A_{n_p}}(\bigotimes_r
    (\mathbb{R}^{n_r})^{\otimes k_r}, \bigotimes_r (\mathbb{R}^{n_r})^{\otimes l_r})
    \simeq_{\mathbb{R}} \bigotimes_r \mathrm{Hom}_{A_{n_r}}((\mathbb{R}^{n_r})^{\otimes k_r},
    (\mathbb{R}^{n_r})^{\otimes l_r})$ and $p$-fold tensor/Kronecker basis for
    $\forall r, 2 \le n_r$ (equations (38)–(39)).
* **Appendix A ($k = 2, l = 1$)**:
  * `Papers.arxiv_2301_10152.finrank_sn_2_2_1`, `Papers.arxiv_2301_10152.finrank_an_2_2_1`,
    `Papers.arxiv_2301_10152.jellyfishFunctional_top_2_2_1_opposite`,
    `Papers.arxiv_2301_10152.sn_2_2_1_matrix_symm`,
    `Papers.arxiv_2301_10152.an_2_2_1_arbitrary_matrix`,
    `Papers.arxiv_2301_10152.finrank_sn_3_2_1`, `Papers.arxiv_2301_10152.finrank_an_3_2_1`,
    `Papers.arxiv_2301_10152.finrank_sn_4_2_1`, `Papers.arxiv_2301_10152.finrank_an_4_2_1`,
    `Papers.arxiv_2301_10152.finrank_sn_an_ge_five_2_1`:
    explicit dimensions ($4$ vs $8$ at $n = 2$; $5$ vs $9$ at $n = 3$; $5$ vs $6$ at $n = 4$;
    $5$ vs $5$ for $n \ge 5$), jellyfish values $\pm 1$, and $2 \times 4$ matrix forms.

## Source correspondence

Source file: `jellyfish.tex` (`arXiv:2301.10152v1`):
* Section 7.1: `featureAnRep`, `anFeatureBasisIntertwiner`,
  `anFeatureIntertwiningBasis`, `finrank_anFeatureIntertwiningMap`.
* Section 7.2: `anBiasEquivHomZero`, `finrank_anBiasSubmodule`.
* Section 9:
  `LocalAltGroup`, `externalTensorPowerAnRep`, `externalTensorIntertwining`,
  `externalTensorIntertwiningEquiv`, `externalAnIntertwiningBasis`,
  `finrank_externalAnIntertwiningMap`.
* Appendix A:
  `finrank_sn_2_2_1`, `finrank_an_2_2_1`, `jellyfishFunctional_top_2_2_1_opposite`,
  `sn_2_2_1_matrix_symm`, `an_2_2_1_arbitrary_matrix`,
  `finrank_sn_3_2_1`, `finrank_an_3_2_1`, `finrank_sn_4_2_1`, `finrank_an_4_2_1`,
  `finrank_sn_an_ge_five_2_1`.

## Formalization notes

* Appendix A (lines 1808–1815) states that for $n \ge 4$, none of the set partitions in
  $\Pi_{1+2, n}$ split so $\dim \mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes 2},
  \mathbb{R}^n) = \dim \mathrm{Hom}_{S_n}((\mathbb{R}^n)^{\otimes 2}, \mathbb{R}^n) = 5$.
  At $n = 4$, the discrete partition $\{1 \mid 2 \mid 3\}$ has $3 = n - 1$ blocks and splits
  into two $A_4$-orbits of size $12$, so $\dim \mathrm{Hom}_{A_4}((\mathbb{R}^4)^{\otimes 2},
  \mathbb{R}^4) = 6 \ne 5$ (`finrank_an_4_2_1`); equality with dimension $5$ holds for $n \ge 5$
  (`finrank_sn_an_ge_five_2_1`).
-/

@[expose] public section

open scoped Finset Matrix TensorProduct

namespace Papers.arxiv_2301_10152

/-! ### Section 7.1: Adding feature channels
$(\mathbb{R}^n)^{\otimes k} \otimes \mathbb{R}^{d_k}$ -/

/-- The representation of $A_n$ on $(\mathbb{R}^n)^{\otimes k} \otimes \mathbb{R}^d$, acting via
$\rho_k$ on the tensor-power factor and trivially on the $d$-dimensional feature space. -/
noncomputable def featureAnRep (n k d : ℕ) :
    Representation ℝ (alternatingGroup (Fin n)) ((⨂[ℝ]^k (Fin n → ℝ)) ⊗[ℝ] (Fin d → ℝ)) :=
  Representation.tprod (tensorPowerAnRep n k)
    (Representation.trivial ℝ (alternatingGroup (Fin n)) (Fin d → ℝ))

/-- Standard basis of $(\mathbb{R}^n)^{\otimes k} \otimes \mathbb{R}^d$ indexed by
`((Fin k → Fin n) × Fin d)`. -/
noncomputable def featureTensorBasis (n k d : ℕ) :
    Module.Basis ((Fin k → Fin n) × Fin d) ℝ ((⨂[ℝ]^k (Fin n → ℝ)) ⊗[ℝ] (Fin d → ℝ)) :=
  (TauCeti.tensorPowerBasis ℝ n k).tensorProduct (Pi.basisFun ℝ (Fin d))

/-- Action of $g \in A_n$ on a standard basis element $e_J \otimes e_j$ of
$(\mathbb{R}^n)^{\otimes k} \otimes \mathbb{R}^d$. -/
@[simp]
theorem featureAnRep_featureTensorBasis (n k d : ℕ) (g : alternatingGroup (Fin n))
    (J : Fin k → Fin n) (j : Fin d) :
    featureAnRep n k d g (featureTensorBasis n k d (J, j)) =
      featureTensorBasis n k d ((g : Equiv.Perm (Fin n)) ∘ J, j) := by
  simp only [featureAnRep, featureTensorBasis, Module.Basis.tensorProduct_apply,
    Representation.tprod_apply, TensorProduct.map_tmul, tensorPowerAnRep_tensorPowerBasis,
    Representation.trivial_apply]

private theorem repr_featureAnRep_apply (n l d : ℕ) (g : alternatingGroup (Fin n))
    (z : (⨂[ℝ]^l (Fin n → ℝ)) ⊗[ℝ] (Fin d → ℝ)) (I : Fin l → Fin n) (i : Fin d) :
    (featureTensorBasis n l d).repr (featureAnRep n l d g z) (I, i) =
      (featureTensorBasis n l d).repr z ((g : Equiv.Perm (Fin n)).symm ∘ I, i) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp [featureTensorBasis, featureAnRep, Representation.tprod_apply, TensorProduct.map_tmul,
      Module.Basis.tensorProduct_repr_tmul_apply, tensorPowerAnRep_apply,
      repr_tensorPowerSnRep_apply]
  | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- Basis matrix $E_{I, i, J, j}$-summed over the $A_n$-orbit indexed by `idx`, `i`, `j`
(Section 7.1, equation (33)). -/
noncomputable def anFeatureBasisMatrix {l k n d_l d_k : ℕ}
    (idx : AnBasisIndex (l + k) n) (i : Fin d_l) (j : Fin d_k) :
    Matrix ((Fin l → Fin n) × Fin d_l) ((Fin k → Fin n) × Fin d_k) ℝ :=
  fun (I, i') (J, j') ↦ if i' = i ∧ j' = j then anBasisMatrix idx I J else 0

/-- The $A_n$-equivariant feature-channel linear map $X_{\pi, i, j}$, $X_{\pi, i, j}^+$, or
$X_{\pi, i, j}^-$ in $\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k} \otimes \mathbb{R}^{d_k},
(\mathbb{R}^n)^{\otimes l} \otimes \mathbb{R}^{d_l})$. -/
noncomputable def anFeatureBasisIntertwiner {n k l d_k d_l : ℕ}
    (idx : AnBasisIndex (l + k) n) (i : Fin d_l) (j : Fin d_k) :
    Representation.IntertwiningMap (featureAnRep n k d_k) (featureAnRep n l d_l) where
  toLinearMap :=
    Matrix.toLin (featureTensorBasis n k d_k) (featureTensorBasis n l d_l)
      (anFeatureBasisMatrix idx i j)
  isIntertwining' g := by
    apply (featureTensorBasis n k d_k).ext
    rintro ⟨J, j'⟩
    apply (featureTensorBasis n l d_l).repr.injective
    ext ⟨I', i'⟩
    obtain ⟨I, rfl⟩ : ∃ I, (g : Equiv.Perm (Fin n)) ∘ I = I' :=
      ⟨(g : Equiv.Perm (Fin n)).symm ∘ I', by funext a; simp⟩
    have hcomp : (g : Equiv.Perm (Fin n)).symm ∘ ((g : Equiv.Perm (Fin n)) ∘ I) = I := by
      funext a
      simp
    simp only [LinearMap.comp_apply, featureAnRep_featureTensorBasis, repr_featureAnRep_apply,
      hcomp, ← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin, anFeatureBasisMatrix,
      anBasisMatrix_comp_alt]

@[simp]
theorem toMatrix_anFeatureBasisIntertwiner {n k l d_k d_l : ℕ}
    (idx : AnBasisIndex (l + k) n) (i : Fin d_l) (j : Fin d_k) :
    LinearMap.toMatrix (featureTensorBasis n k d_k) (featureTensorBasis n l d_l)
      (anFeatureBasisIntertwiner idx i j).toLinearMap = anFeatureBasisMatrix idx i j := by
  rw [anFeatureBasisIntertwiner, LinearMap.toMatrix_toLin]

private theorem featureIntertwiningMap_toLinearMap_sum {n k l d_k d_l : ℕ}
    {ι : Type*} (s : Finset ι)
    (f : ι → Representation.IntertwiningMap (featureAnRep n k d_k) (featureAnRep n l d_l)) :
    (∑ a ∈ s, f a).toLinearMap = ∑ a ∈ s, (f a).toLinearMap := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).toLinearMap + ·) ih

/-- Linear independence of $\{X_{\pi, i, j}\} \cup \{X_{\pi, i, j}^+, X_{\pi, i, j}^-\}$ for
$2 \le n$. -/
theorem linearIndependent_anFeatureBasisIntertwiner (n k l d_k d_l : ℕ) (hn : 2 ≤ n) :
    LinearIndependent ℝ
      (fun p : AnBasisIndex (l + k) n × Fin d_l × Fin d_k ↦
        anFeatureBasisIntertwiner p.1 p.2.1 p.2.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨idx, i, j⟩
  have h0 :
      LinearMap.toMatrix (featureTensorBasis n k d_k) (featureTensorBasis n l d_l)
        (∑ p, c p • anFeatureBasisIntertwiner p.1 p.2.1 p.2.2).toLinearMap
        (leftTuple (anBasisRepTuple hn idx), i) (rightTuple (anBasisRepTuple hn idx), j) = 0 := by
    rw [hc]
    simp
  rw [featureIntertwiningMap_toLinearMap_sum] at h0
  simp only [Representation.IntertwiningMap.toLinearMap_smul, map_sum, map_smul,
    toMatrix_anFeatureBasisIntertwiner, Matrix.sum_apply, Matrix.smul_apply,
    anFeatureBasisMatrix, anBasisMatrix_repTuple_apply hn, smul_eq_mul] at h0
  rw [Finset.sum_eq_single (idx, i, j)] at h0
  · simpa using h0
  · rintro ⟨idx', i', j'⟩ _ hne
    by_cases hij : i = i' ∧ j = j'
    · have hidx : idx ≠ idx' := fun h ↦
        hne (Prod.ext (h.symm : (idx', i', j').1 = (idx, i, j).1) (Prod.ext hij.1.symm hij.2.symm))
      simp [hij.1, hij.2, hidx]
    · simp [hij]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Every $f \in \mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k} \otimes \mathbb{R}^{d_k},
(\mathbb{R}^n)^{\otimes l} \otimes \mathbb{R}^{d_l})$ (for $2 \le n$) is a linear combination of
`anFeatureBasisIntertwiner idx i j`. -/
theorem eq_sum_anFeatureBasisIntertwiner (n k l d_k d_l : ℕ) (hn : 2 ≤ n)
    (f : Representation.IntertwiningMap (featureAnRep n k d_k) (featureAnRep n l d_l)) :
    f = ∑ p : AnBasisIndex (l + k) n × Fin d_l × Fin d_k,
      (LinearMap.toMatrix (featureTensorBasis n k d_k) (featureTensorBasis n l d_l) f.toLinearMap
        (leftTuple (anBasisRepTuple hn p.1), p.2.1)
        (rightTuple (anBasisRepTuple hn p.1), p.2.2)) •
        anFeatureBasisIntertwiner p.1 p.2.1 p.2.2 := by
  apply Representation.IntertwiningMap.ext
  apply (LinearMap.toMatrix (featureTensorBasis n k d_k) (featureTensorBasis n l d_l)).injective
  ext ⟨I, i⟩ ⟨J, j⟩
  obtain ⟨idx₀, g, hg, hmat⟩ := exists_anBasisIndex_orbit hn (concatTuple I J)
  simp only [leftTuple_concatTuple, rightTuple_concatTuple] at hmat
  have hI : (g : Equiv.Perm (Fin n)) ∘ leftTuple (anBasisRepTuple hn idx₀) = I := by
    have hl := congrArg leftTuple hg
    simpa using hl
  have hJ : (g : Equiv.Perm (Fin n)) ∘ rightTuple (anBasisRepTuple hn idx₀) = J := by
    have hr := congrArg rightTuple hg
    simpa using hr
  have hf_inv :
      LinearMap.toMatrix (featureTensorBasis n k d_k) (featureTensorBasis n l d_l) f.toLinearMap
        ((g : Equiv.Perm (Fin n)) ∘ leftTuple (anBasisRepTuple hn idx₀), i)
        ((g : Equiv.Perm (Fin n)) ∘ rightTuple (anBasisRepTuple hn idx₀), j) =
      LinearMap.toMatrix (featureTensorBasis n k d_k) (featureTensorBasis n l d_l) f.toLinearMap
        (leftTuple (anBasisRepTuple hn idx₀), i)
        (rightTuple (anBasisRepTuple hn idx₀), j) := by
    have hfg := LinearMap.congr_fun (f.isIntertwining' g)
      (featureTensorBasis n k d_k (rightTuple (anBasisRepTuple hn idx₀), j))
    simp only [LinearMap.comp_apply, featureAnRep_featureTensorBasis] at hfg
    have hcomp :
        (g : Equiv.Perm (Fin n)).symm ∘
          ((g : Equiv.Perm (Fin n)) ∘ leftTuple (anBasisRepTuple hn idx₀)) =
        leftTuple (anBasisRepTuple hn idx₀) := by
      funext a
      simp
    simp only [LinearMap.toMatrix_apply, hfg, repr_featureAnRep_apply, hcomp]
  rw [featureIntertwiningMap_toLinearMap_sum, ← hI, ← hJ, hf_inv]
  simp only [Representation.IntertwiningMap.toLinearMap_smul, map_sum, map_smul,
    toMatrix_anFeatureBasisIntertwiner, Matrix.sum_apply, Matrix.smul_apply,
    anFeatureBasisMatrix, hI, hJ, hmat, smul_eq_mul]
  rw [Finset.sum_eq_single (idx₀, i, j)]
  · simp
  · rintro ⟨idx', i', j'⟩ _ hne
    by_cases hij : i = i' ∧ j = j'
    · have hidx : idx' ≠ idx₀ := fun h ↦
        hne (Prod.ext (h : (idx', i', j').1 = (idx₀, i, j).1) (Prod.ext hij.1.symm hij.2.symm))
      simp [hij.1, hij.2, hidx]
    · simp [hij]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Basis with features (Section 7.1, equation (33))**: for $2 \le n$,
$\{X_{\pi, i, j}\} \cup \{X_{\pi, i, j}^+, X_{\pi, i, j}^-\}$ forms a basis of
$\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k} \otimes \mathbb{R}^{d_k},
(\mathbb{R}^n)^{\otimes l} \otimes \mathbb{R}^{d_l})$. -/
noncomputable def anFeatureIntertwiningBasis (n k l d_k d_l : ℕ) (hn : 2 ≤ n) :
    Module.Basis (AnBasisIndex (l + k) n × Fin d_l × Fin d_k) ℝ
      (Representation.IntertwiningMap (featureAnRep n k d_k) (featureAnRep n l d_l)) :=
  Module.Basis.mk (linearIndependent_anFeatureBasisIntertwiner n k l d_k d_l hn) fun f _ ↦ by
    rw [eq_sum_anFeatureBasisIntertwiner n k l d_k d_l hn f]
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- Dimension of $\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k} \otimes \mathbb{R}^{d_k},
(\mathbb{R}^n)^{\otimes l} \otimes \mathbb{R}^{d_l})$ for $2 \le n$. -/
theorem finrank_anFeatureIntertwiningMap (n k l d_k d_l : ℕ) (hn : 2 ≤ n) :
    Module.finrank ℝ
        (Representation.IntertwiningMap (featureAnRep n k d_k) (featureAnRep n l d_l)) =
      d_l * d_k * anHomDimension (l + k) n := by
  rw [Module.finrank_eq_card_basis (anFeatureIntertwiningBasis n k l d_k d_l hn),
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    card_anBasisIndex _ _ hn]
  ring

/-! ### Section 7.2: Adding $A_n$-equivariant bias terms -/

/-- A constant bias map $v \mapsto c$ from $(\mathbb{R}^n)^{\otimes k}$ to
$(\mathbb{R}^n)^{\otimes l}$ is $A_n$-equivariant iff $c = \rho_l(g)(c)$ for all $g \in A_n$
(equation (36)). -/
theorem isGroupEquivariant_const_an_iff (n k l : ℕ) (c : ⨂[ℝ]^l (Fin n → ℝ)) :
    IsGroupEquivariant (tensorPowerAnRep n k) (tensorPowerAnRep n l) (fun _ ↦ c) ↔
      ∀ g : alternatingGroup (Fin n), tensorPowerAnRep n l g c = c :=
  ⟨fun h g ↦ (h g 0).symm, fun h g _ ↦ (h g).symm⟩

/-- The submodule of $A_n$-invariant bias vectors $c \in (\mathbb{R}^n)^{\otimes l}$. -/
noncomputable def anBiasSubmodule (n l : ℕ) : Submodule ℝ (⨂[ℝ]^l (Fin n → ℝ)) :=
  (tensorPowerAnRep n l).invariants

/-- **Section 7.2 (equation (37))**: the space of $A_n$-invariant bias vectors
$c \in (\mathbb{R}^n)^{\otimes l}$ is canonically $\mathbb{R}$-linearly isomorphic to
$\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes 0}, (\mathbb{R}^n)^{\otimes l})$. -/
noncomputable def anBiasEquivHomZero (n l : ℕ) :
    anBiasSubmodule n l ≃ₗ[ℝ]
      Representation.IntertwiningMap (tensorPowerAnRep n 0) (tensorPowerAnRep n l) where
  toFun c :=
    { toLinearMap :=
        LinearMap.toSpanSingleton ℝ (⨂[ℝ]^l (Fin n → ℝ)) c.1 ∘ₗ
          (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap
      isIntertwining' := fun g ↦ by
        apply LinearMap.ext
        intro x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.toSpanSingleton_apply,
          tensorPowerAnRep_apply, tensorPowerSnRep_def, Representation.tensorPower_zero_apply,
          LinearMap.id_apply, map_smul]
        rw [← tensorPowerSnRep_def, ← tensorPowerAnRep_apply, c.2 g] }
  map_add' c₁ c₂ := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    simp
  map_smul' r c := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    simp [smul_smul, mul_comm]
  invFun f :=
    ⟨f ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1), fun g ↦ by
      have hg := LinearMap.congr_fun (f.isIntertwining' g)
        ((PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1)
      simp only [LinearMap.comp_apply, tensorPowerAnRep_apply, tensorPowerSnRep_def,
        Representation.tensorPower_zero_apply, LinearMap.id_apply] at hg
      exact hg.symm⟩
  left_inv c := by
    ext
    simp
  right_inv f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    have hx : x = (PiTensorProduct.isEmptyEquiv (Fin 0) x) •
        (PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1 := by
      apply (PiTensorProduct.isEmptyEquiv (Fin 0)).injective
      simp
    conv_rhs => rw [hx]
    simp [map_smul]

/-- Dimension of the $A_n$-invariant bias space in $(\mathbb{R}^n)^{\otimes l}$ for $2 \le n$:
equals `anHomDimension (l + 0) n`. -/
theorem finrank_anBiasSubmodule (n l : ℕ) (hn : 2 ≤ n) :
    Module.finrank ℝ (anBiasSubmodule n l) = anHomDimension (l + 0) n := by
  rw [(anBiasEquivHomZero n l).finrank_eq, finrank_anIntertwiningMap n 0 l hn]

/-! ### Section 9: Equivariance to local symmetries $A_{n_1} \times \dots \times A_{n_p}$ -/

/-- Direct product of alternating groups $A_{n_1} \times \dots \times A_{n_p}$. -/
abbrev LocalAltGroup {p : ℕ} (n : Fin p → ℕ) :=
  ∀ r : Fin p, alternatingGroup (Fin (n r))

/-- External tensor product representation of $A_{n_1} \times \dots \times A_{n_p}$ on
$\bigotimes_{r=1}^p (\mathbb{R}^{n_r})^{\otimes k_r}$ (equation (38)). -/
noncomputable def externalTensorPowerAnRep {p : ℕ} (n k : Fin p → ℕ) :
    Representation ℝ (LocalAltGroup n)
      (⨂[ℝ] r : Fin p, ⨂[ℝ]^(k r) (Fin (n r) → ℝ)) :=
  Representation.piTensorProduct fun r ↦
    (tensorPowerAnRep (n r) (k r)).comp
      (Pi.evalMonoidHom (fun r : Fin p ↦ alternatingGroup (Fin (n r))) r)

/-- Pull back a single-factor $A_{n_r}$-intertwiner to the product group
$A_{n_1} \times \dots \times A_{n_p}$. -/
def liftFactorIntertwiner {p : ℕ} (n k l : Fin p → ℕ) (r : Fin p)
    (f : Representation.IntertwiningMap (tensorPowerAnRep (n r) (k r))
      (tensorPowerAnRep (n r) (l r))) :
    Representation.IntertwiningMap
      ((tensorPowerAnRep (n r) (k r)).comp
        (Pi.evalMonoidHom (fun r : Fin p ↦ alternatingGroup (Fin (n r))) r))
      ((tensorPowerAnRep (n r) (l r)).comp
        (Pi.evalMonoidHom (fun r : Fin p ↦ alternatingGroup (Fin (n r))) r)) where
  toLinearMap := f.toLinearMap
  isIntertwining' := fun g ↦ f.isIntertwining' (g r)

@[simp]
theorem liftFactorIntertwiner_apply {p : ℕ} (n k l : Fin p → ℕ) (r : Fin p)
    (f : Representation.IntertwiningMap (tensorPowerAnRep (n r) (k r))
      (tensorPowerAnRep (n r) (l r)))
    (v : ⨂[ℝ]^(k r) (Fin (n r) → ℝ)) :
    liftFactorIntertwiner n k l r f v = f v :=
  rfl

/-- External tensor product of single-factor $A_{n_r}$-intertwiners on
$\bigotimes_{r=1}^p (\mathbb{R}^{n_r})^{\otimes k_r}$. -/
noncomputable def liftFactorPiTensor {p : ℕ} (n k l : Fin p → ℕ)
    (f : ∀ r : Fin p,
      Representation.IntertwiningMap (tensorPowerAnRep (n r) (k r))
        (tensorPowerAnRep (n r) (l r))) :
    Representation.IntertwiningMap (externalTensorPowerAnRep n k)
      (externalTensorPowerAnRep n l) :=
  Representation.IntertwiningMap.piTensorProduct fun r ↦
    liftFactorIntertwiner n k l r (f r)

@[simp]
theorem liftFactorPiTensor_apply_tprod {p : ℕ} (n k l : Fin p → ℕ)
    (f : ∀ r : Fin p,
      Representation.IntertwiningMap (tensorPowerAnRep (n r) (k r))
        (tensorPowerAnRep (n r) (l r)))
    (t : ∀ r : Fin p, ⨂[ℝ]^(k r) (Fin (n r) → ℝ)) :
    liftFactorPiTensor n k l f (PiTensorProduct.tprod ℝ t) =
      PiTensorProduct.tprod ℝ fun r ↦ f r (t r) :=
  Representation.IntertwiningMap.piTensorProduct_apply_tprod _ t

/-- Canonical linear map from $\bigotimes_{r=1}^p \mathrm{Hom}_{A_{n_r}}(
(\mathbb{R}^{n_r})^{\otimes k_r}, (\mathbb{R}^{n_r})^{\otimes l_r})$ to
$\mathrm{Hom}_{A_{n_1} \times \dots \times A_{n_p}}(
\bigotimes_r (\mathbb{R}^{n_r})^{\otimes k_r}, \bigotimes_r (\mathbb{R}^{n_r})^{\otimes l_r})$
sending a pure tensor $\bigotimes_r f_r$ to the external tensor product operator (equation (39)). -/
noncomputable def externalTensorIntertwining {p : ℕ} (n k l : Fin p → ℕ) :
    (⨂[ℝ] r : Fin p,
      Representation.IntertwiningMap (tensorPowerAnRep (n r) (k r))
        (tensorPowerAnRep (n r) (l r))) →ₗ[ℝ]
      Representation.IntertwiningMap (externalTensorPowerAnRep n k)
        (externalTensorPowerAnRep n l) :=
  PiTensorProduct.lift
    { toFun := liftFactorPiTensor n k l
      map_update_add' := fun m r x y ↦ by
        classical
        apply Representation.IntertwiningMap.ext
        apply PiTensorProduct.ext
        ext t
        simp only [LinearMap.compMultilinearMap_apply,
          Representation.IntertwiningMap.add_toLinearMap, LinearMap.add_apply,
          Representation.IntertwiningMap.coe_toLinearMap, liftFactorPiTensor_apply_tprod]
        have hupd : (fun i ↦ (Function.update m r (x + y) i) (t i)) =
            Function.update (fun i ↦ (m i) (t i)) r ((x + y) (t r)) := by
          funext i
          by_cases hi : i = r
          · subst hi; simp
          · simp [hi]
        have hx : (fun i ↦ (Function.update m r x i) (t i)) =
            Function.update (fun i ↦ (m i) (t i)) r (x (t r)) := by
          funext i
          by_cases hi : i = r
          · subst hi; simp
          · simp [hi]
        have hy : (fun i ↦ (Function.update m r y i) (t i)) =
            Function.update (fun i ↦ (m i) (t i)) r (y (t r)) := by
          funext i
          by_cases hi : i = r
          · subst hi; simp
          · simp [hi]
        have hxy : (x + y) (t r) = x (t r) + y (t r) := rfl
        rw [hupd, hx, hy, hxy, MultilinearMap.map_update_add]
      map_update_smul' := fun m r c x ↦ by
        classical
        apply Representation.IntertwiningMap.ext
        apply PiTensorProduct.ext
        ext t
        simp only [LinearMap.compMultilinearMap_apply,
          Representation.IntertwiningMap.toLinearMap_smul, LinearMap.smul_apply,
          Representation.IntertwiningMap.coe_toLinearMap, liftFactorPiTensor_apply_tprod]
        have hupd : (fun i ↦ (Function.update m r (c • x) i) (t i)) =
            Function.update (fun i ↦ (m i) (t i)) r ((c • x) (t r)) := by
          funext i
          by_cases hi : i = r
          · subst hi; simp
          · simp [hi]
        have hx : (fun i ↦ (Function.update m r x i) (t i)) =
            Function.update (fun i ↦ (m i) (t i)) r (x (t r)) := by
          funext i
          by_cases hi : i = r
          · subst hi; simp
          · simp [hi]
        rw [hupd, hx, Representation.IntertwiningMap.smul_apply,
          MultilinearMap.map_update_smul] }

@[simp]
theorem externalTensorIntertwining_tprod_apply_tprod {p : ℕ} (n k l : Fin p → ℕ)
    (f : ∀ r : Fin p,
      Representation.IntertwiningMap (tensorPowerAnRep (n r) (k r))
        (tensorPowerAnRep (n r) (l r)))
    (t : ∀ r : Fin p, ⨂[ℝ]^(k r) (Fin (n r) → ℝ)) :
    externalTensorIntertwining n k l (PiTensorProduct.tprod ℝ f)
        (PiTensorProduct.tprod ℝ t) =
      PiTensorProduct.tprod ℝ fun r ↦ f r (t r) :=
  calc
    externalTensorIntertwining n k l (PiTensorProduct.tprod ℝ f)
        (PiTensorProduct.tprod ℝ t) =
      liftFactorPiTensor n k l f (PiTensorProduct.tprod ℝ t) :=
      LinearMap.congr_fun
        (congrArg Representation.IntertwiningMap.toLinearMap (PiTensorProduct.lift.tprod f))
        (PiTensorProduct.tprod ℝ t)
    _ = PiTensorProduct.tprod ℝ fun r ↦ f r (t r) :=
      liftFactorPiTensor_apply_tprod n k l f t

/-- Standard product basis of $\bigotimes_{r=1}^p (\mathbb{R}^{n_r})^{\otimes k_r}$. -/
noncomputable def externalTensorBasis {p : ℕ} (n k : Fin p → ℕ) :
    Module.Basis (∀ r : Fin p, Fin (k r) → Fin (n r)) ℝ
      (⨂[ℝ] r : Fin p, ⨂[ℝ]^(k r) (Fin (n r) → ℝ)) :=
  _root_.Basis.piTensorProduct fun r ↦ TauCeti.tensorPowerBasis ℝ (n r) (k r)

@[simp]
theorem externalTensorBasis_apply {p : ℕ} (n k : Fin p → ℕ)
    (I : ∀ r : Fin p, Fin (k r) → Fin (n r)) :
    externalTensorBasis n k I =
      PiTensorProduct.tprod ℝ fun r ↦ TauCeti.tensorPowerBasis ℝ (n r) (k r) (I r) :=
  _root_.Basis.piTensorProduct_apply _ I

@[simp]
theorem externalTensorBasis_repr_tprod_apply {p : ℕ} (n k : Fin p → ℕ)
    (t : ∀ r : Fin p, ⨂[ℝ]^(k r) (Fin (n r) → ℝ))
    (I : ∀ r : Fin p, Fin (k r) → Fin (n r)) :
    (externalTensorBasis n k).repr (PiTensorProduct.tprod ℝ t) I =
      ∏ r : Fin p, (TauCeti.tensorPowerBasis ℝ (n r) (k r)).repr (t r) (I r) :=
  _root_.Basis.piTensorProduct_repr_tprod_apply _ t I

@[simp]
theorem externalTensorPowerAnRep_apply_tprod {p : ℕ} (n k : Fin p → ℕ)
    (g : LocalAltGroup n) (t : ∀ r : Fin p, ⨂[ℝ]^(k r) (Fin (n r) → ℝ)) :
    externalTensorPowerAnRep n k g (PiTensorProduct.tprod ℝ t) =
      PiTensorProduct.tprod ℝ fun r ↦ tensorPowerAnRep (n r) (k r) (g r) (t r) :=
  Representation.piTensorProduct_apply_tprod _ g t

private theorem repr_externalTensorPowerAnRep_apply {p : ℕ} (n l : Fin p → ℕ)
    (g : LocalAltGroup n) (z : ⨂[ℝ] r : Fin p, ⨂[ℝ]^(l r) (Fin (n r) → ℝ))
    (I : ∀ r : Fin p, Fin (l r) → Fin (n r)) :
    (externalTensorBasis n l).repr (externalTensorPowerAnRep n l g z) I =
      (externalTensorBasis n l).repr z fun r ↦ (g r : Equiv.Perm (Fin (n r))).symm ∘ I r := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c t =>
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, externalTensorPowerAnRep_apply_tprod,
      externalTensorBasis_repr_tprod_apply, tensorPowerAnRep_apply, repr_tensorPowerSnRep_apply]
  | add z₁ z₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

/-- The $p$-fold tensor/Kronecker product of factor basis intertwiners indexed by
`idx : ∀ r : Fin p, AnBasisIndex (l r + k r) (n r)`. -/
noncomputable def externalAnBasisIntertwiner {p : ℕ} (n k l : Fin p → ℕ)
    (idx : ∀ r : Fin p, AnBasisIndex (l r + k r) (n r)) :
    Representation.IntertwiningMap (externalTensorPowerAnRep n k)
      (externalTensorPowerAnRep n l) :=
  externalTensorIntertwining n k l (PiTensorProduct.tprod ℝ fun r ↦ anBasisIntertwiner (idx r))

/-- Matrix entries of `externalAnBasisIntertwiner n k l idx` in `externalTensorBasis` are
products of the factor basis matrices (Kronecker product structure, Section 9). -/
@[simp]
theorem toMatrix_externalAnBasisIntertwiner_apply {p : ℕ} (n k l : Fin p → ℕ)
    (idx : ∀ r : Fin p, AnBasisIndex (l r + k r) (n r))
    (I : ∀ r : Fin p, Fin (l r) → Fin (n r))
    (J : ∀ r : Fin p, Fin (k r) → Fin (n r)) :
    LinearMap.toMatrix (externalTensorBasis n k) (externalTensorBasis n l)
        (externalAnBasisIntertwiner n k l idx).toLinearMap I J =
      ∏ r : Fin p, anBasisMatrix (idx r) (I r) (J r) := by
  simp only [LinearMap.toMatrix_apply, externalAnBasisIntertwiner,
    Representation.IntertwiningMap.coe_toLinearMap, externalTensorBasis_apply,
    externalTensorIntertwining_tprod_apply_tprod, externalTensorBasis_repr_tprod_apply,
    ← toMatrix_anBasisIntertwiner]

private theorem externalIntertwiningMap_toLinearMap_sum {p : ℕ} (n k l : Fin p → ℕ)
    {ι : Type*} (s : Finset ι)
    (f : ι → Representation.IntertwiningMap (externalTensorPowerAnRep n k)
      (externalTensorPowerAnRep n l)) :
    (∑ a ∈ s, f a).toLinearMap = ∑ a ∈ s, (f a).toLinearMap := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).toLinearMap + ·) ih

/-- Linear independence of the $p$-fold tensor products of factor basis intertwiners when
$\forall r, 2 \le n_r$. -/
theorem linearIndependent_externalAnBasisIntertwiner {p : ℕ} (n k l : Fin p → ℕ)
    (hn : ∀ r : Fin p, 2 ≤ n r) :
    LinearIndependent ℝ (externalAnBasisIntertwiner n k l) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc idx
  have h0 :
      LinearMap.toMatrix (externalTensorBasis n k) (externalTensorBasis n l)
        (∑ idx', c idx' • externalAnBasisIntertwiner n k l idx').toLinearMap
        (fun r ↦ leftTuple (anBasisRepTuple (hn r) (idx r)))
        (fun r ↦ rightTuple (anBasisRepTuple (hn r) (idx r))) = 0 := by
    rw [hc]
    simp
  rw [externalIntertwiningMap_toLinearMap_sum] at h0
  simp only [Representation.IntertwiningMap.toLinearMap_smul, map_sum, map_smul,
    toMatrix_externalAnBasisIntertwiner_apply, Matrix.sum_apply, Matrix.smul_apply,
    anBasisMatrix_repTuple_apply (hn _), smul_eq_mul] at h0
  rw [Finset.sum_eq_single idx] at h0
  · simpa using h0
  · intro idx' _ hne
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin p, idx r₀ ≠ idx' r₀ := by
      by_contra hall
      push Not at hall
      exact hne (funext hall).symm
    have hprod : (∏ r : Fin p, if idx r = idx' r then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
    simp [hprod]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Spanning of $\mathrm{Hom}_{A_{n_1} \times \dots \times A_{n_p}}(
\bigotimes_r (\mathbb{R}^{n_r})^{\otimes k_r}, \bigotimes_r (\mathbb{R}^{n_r})^{\otimes l_r})$
by $p$-fold tensor products of factor basis intertwiners when $\forall r, 2 \le n_r$. -/
theorem eq_sum_externalAnBasisIntertwiner {p : ℕ} (n k l : Fin p → ℕ)
    (hn : ∀ r : Fin p, 2 ≤ n r)
    (f : Representation.IntertwiningMap (externalTensorPowerAnRep n k)
      (externalTensorPowerAnRep n l)) :
    f = ∑ idx : ∀ r : Fin p, AnBasisIndex (l r + k r) (n r),
      (LinearMap.toMatrix (externalTensorBasis n k) (externalTensorBasis n l) f.toLinearMap
        (fun r ↦ leftTuple (anBasisRepTuple (hn r) (idx r)))
        (fun r ↦ rightTuple (anBasisRepTuple (hn r) (idx r)))) •
        externalAnBasisIntertwiner n k l idx := by
  apply Representation.IntertwiningMap.ext
  apply (LinearMap.toMatrix (externalTensorBasis n k) (externalTensorBasis n l)).injective
  ext I J
  choose idx₀ g hg hmat using
    fun r : Fin p ↦ exists_anBasisIndex_orbit (hn r) (concatTuple (I r) (J r))
  have hmat' : ∀ r idx,
      anBasisMatrix idx (I r) (J r) = if idx = idx₀ r then 1 else 0 := by
    intro r idx
    have hr := hmat r idx
    simp only [leftTuple_concatTuple, rightTuple_concatTuple] at hr
    exact hr
  have hI : ∀ r, (g r : Equiv.Perm (Fin (n r))) ∘ leftTuple (anBasisRepTuple (hn r) (idx₀ r)) =
      I r := by
    intro r
    have hl := congrArg leftTuple (hg r)
    simpa using hl
  have hJ : ∀ r, (g r : Equiv.Perm (Fin (n r))) ∘ rightTuple (anBasisRepTuple (hn r) (idx₀ r)) =
      J r := by
    intro r
    have hr := congrArg rightTuple (hg r)
    simpa using hr
  have hf_inv :
      LinearMap.toMatrix (externalTensorBasis n k) (externalTensorBasis n l) f.toLinearMap
        (fun r ↦ (g r : Equiv.Perm (Fin (n r))) ∘ leftTuple (anBasisRepTuple (hn r) (idx₀ r)))
        (fun r ↦ (g r : Equiv.Perm (Fin (n r))) ∘ rightTuple (anBasisRepTuple (hn r) (idx₀ r))) =
      LinearMap.toMatrix (externalTensorBasis n k) (externalTensorBasis n l) f.toLinearMap
        (fun r ↦ leftTuple (anBasisRepTuple (hn r) (idx₀ r)))
        (fun r ↦ rightTuple (anBasisRepTuple (hn r) (idx₀ r))) := by
    have hfg := LinearMap.congr_fun (f.isIntertwining' g)
      (externalTensorBasis n k fun r ↦ rightTuple (anBasisRepTuple (hn r) (idx₀ r)))
    have hact :
        externalTensorPowerAnRep n k g
            (externalTensorBasis n k fun r ↦ rightTuple (anBasisRepTuple (hn r) (idx₀ r))) =
          externalTensorBasis n k fun r ↦
            (g r : Equiv.Perm (Fin (n r))) ∘ rightTuple (anBasisRepTuple (hn r) (idx₀ r)) := by
      simp only [externalTensorBasis_apply, externalTensorPowerAnRep_apply_tprod,
        tensorPowerAnRep_tensorPowerBasis]
    simp only [LinearMap.comp_apply, hact] at hfg
    have hcomp :
        (fun r ↦ (g r : Equiv.Perm (Fin (n r))).symm ∘
          ((g r : Equiv.Perm (Fin (n r))) ∘ leftTuple (anBasisRepTuple (hn r) (idx₀ r)))) =
        fun r ↦ leftTuple (anBasisRepTuple (hn r) (idx₀ r)) := by
      funext r a
      simp
    simp only [LinearMap.toMatrix_apply, hfg, repr_externalTensorPowerAnRep_apply, hcomp]
  have hI_fn : (fun r ↦ (g r : Equiv.Perm (Fin (n r))) ∘
      leftTuple (anBasisRepTuple (hn r) (idx₀ r))) = I := funext hI
  have hJ_fn : (fun r ↦ (g r : Equiv.Perm (Fin (n r))) ∘
      rightTuple (anBasisRepTuple (hn r) (idx₀ r))) = J := funext hJ
  rw [externalIntertwiningMap_toLinearMap_sum, ← hI_fn, ← hJ_fn, hf_inv]
  simp only [Representation.IntertwiningMap.toLinearMap_smul, map_sum, map_smul,
    toMatrix_externalAnBasisIntertwiner_apply, Matrix.sum_apply, Matrix.smul_apply,
    hI_fn, hJ_fn, hmat', smul_eq_mul]
  rw [Finset.sum_eq_single idx₀]
  · simp
  · intro idx' _ hne
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin p, idx' r₀ ≠ idx₀ r₀ := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    have hprod : (∏ r : Fin p, if idx' r = idx₀ r then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
    simp [hprod]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Basis for local symmetries (Section 9)**: for $\forall r, 2 \le n_r$, the $p$-fold tensor
products of factor basis intertwiners form a basis of
$\mathrm{Hom}_{A_{n_1} \times \dots \times A_{n_p}}(
\bigotimes_r (\mathbb{R}^{n_r})^{\otimes k_r}, \bigotimes_r (\mathbb{R}^{n_r})^{\otimes l_r})$. -/
noncomputable def externalAnIntertwiningBasis {p : ℕ} (n k l : Fin p → ℕ)
    (hn : ∀ r : Fin p, 2 ≤ n r) :
    Module.Basis (∀ r : Fin p, AnBasisIndex (l r + k r) (n r)) ℝ
      (Representation.IntertwiningMap (externalTensorPowerAnRep n k)
        (externalTensorPowerAnRep n l)) :=
  Module.Basis.mk (linearIndependent_externalAnBasisIntertwiner n k l hn) fun f _ ↦ by
    rw [eq_sum_externalAnBasisIntertwiner n k l hn f]
    exact Submodule.sum_mem _ fun idx _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)

/-- **Isomorphism between equations (38) and (39) (Section 9)**: for $\forall r, 2 \le n_r$,
`externalTensorIntertwining` is an $\mathbb{R}$-linear isomorphism
$\bigotimes_{r=1}^p \mathrm{Hom}_{A_{n_r}}((\mathbb{R}^{n_r})^{\otimes k_r},
(\mathbb{R}^{n_r})^{\otimes l_r}) \simeq_{\mathbb{R}}
\mathrm{Hom}_{A_{n_1} \times \dots \times A_{n_p}}(
\bigotimes_r (\mathbb{R}^{n_r})^{\otimes k_r}, \bigotimes_r (\mathbb{R}^{n_r})^{\otimes l_r})$. -/
noncomputable def externalTensorIntertwiningEquiv {p : ℕ} (n k l : Fin p → ℕ)
    (hn : ∀ r : Fin p, 2 ≤ n r) :
    (⨂[ℝ] r : Fin p,
      Representation.IntertwiningMap (tensorPowerAnRep (n r) (k r))
        (tensorPowerAnRep (n r) (l r))) ≃ₗ[ℝ]
      Representation.IntertwiningMap (externalTensorPowerAnRep n k)
        (externalTensorPowerAnRep n l) :=
  (_root_.Basis.piTensorProduct fun r ↦ anIntertwiningBasis (n r) (k r) (l r) (hn r)).equiv
    (externalAnIntertwiningBasis n k l hn) (Equiv.refl _)

/-- The underlying $\mathbb{R}$-linear map of `externalTensorIntertwiningEquiv` coincides with
`externalTensorIntertwining` (Section 9, equations (38)–(39)). -/
theorem externalTensorIntertwiningEquiv_toLinearMap {p : ℕ} (n k l : Fin p → ℕ)
    (hn : ∀ r : Fin p, 2 ≤ n r) :
    (externalTensorIntertwiningEquiv n k l hn).toLinearMap =
      externalTensorIntertwining n k l := by
  apply (_root_.Basis.piTensorProduct fun r ↦
    anIntertwiningBasis (n r) (k r) (l r) (hn r)).ext
  intro idx
  rw [LinearEquiv.coe_coe, externalTensorIntertwiningEquiv, Module.Basis.equiv_apply,
    Equiv.refl_apply, externalAnIntertwiningBasis, Module.Basis.mk_apply,
    _root_.Basis.piTensorProduct_apply]
  simp only [anIntertwiningBasis_apply]
  rfl

/-- Dimension of $\mathrm{Hom}_{A_{n_1} \times \dots \times A_{n_p}}(
\bigotimes_r (\mathbb{R}^{n_r})^{\otimes k_r}, \bigotimes_r (\mathbb{R}^{n_r})^{\otimes l_r})$
for $\forall r, 2 \le n_r$. -/
theorem finrank_externalAnIntertwiningMap {p : ℕ} (n k l : Fin p → ℕ)
    (hn : ∀ r : Fin p, 2 ≤ n r) :
    Module.finrank ℝ
        (Representation.IntertwiningMap (externalTensorPowerAnRep n k)
          (externalTensorPowerAnRep n l)) =
      ∏ r : Fin p, anHomDimension (l r + k r) (n r) := by
  rw [Module.finrank_eq_card_basis (externalAnIntertwiningBasis n k l hn),
    Fintype.card_pi]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  exact card_anBasisIndex _ _ (hn r)

/-! ### Appendix A: Worked examples for $k = 2, l = 1$ -/

/-- **Appendix A ($n = 2, k = 2, l = 1$)**: $\dim \mathrm{Hom}_{S_2}(
(\mathbb{R}^2)^{\otimes 2}, \mathbb{R}^2) = 4$. -/
theorem finrank_sn_2_2_1 :
    Module.finrank ℝ
      (Representation.IntertwiningMap (tensorPowerSnRep 2 2) (tensorPowerSnRep 2 1)) = 4 := by
  rw [finrank_snIntertwiningMap, restrictedBellNumber_def]
  decide

/-- **Appendix A ($n = 2, k = 2, l = 1$)**: $\dim \mathrm{Hom}_{A_2}(
(\mathbb{R}^2)^{\otimes 2}, \mathbb{R}^2) = 8$. -/
theorem finrank_an_2_2_1 :
    Module.finrank ℝ
      (Representation.IntertwiningMap (tensorPowerAnRep 2 2) (tensorPowerAnRep 2 1)) = 8 := by
  rw [finrank_anIntertwiningMap 2 2 1 (by decide), anHomDimension_def]
  decide

/-- The single-block set partition $\pi = \{0, 1, 2\}$ (1-based $\{1, 2, 3\}$) viewed as a
splitting partition in $\Pi_{1+2, 2}$ (Appendix A, equations (47)–(48)). -/
def topSplitting_2_2_1 : SplittingSetPartition (1 + 2) 2 :=
  ⟨⟨⊤, by decide⟩, Or.inl (by decide)⟩

/-- **Appendix A (equations (47)–(48))**: for $\pi = \{1, 2, 3\}$ and $n = 2$, the jellyfish
functional $f_\pi$ evaluates to $+1$ and $-1$ on the two orbit elements $(0,0,0)$ and $(1,1,1)$
(in 1-based indexing, $e_{(1,1,1)}$ and $e_{(2,2,2)}$). -/
theorem jellyfishFunctional_top_2_2_1_opposite :
    jellyfishFunctional topSplitting_2_2_1
        (TauCeti.tensorPowerBasis ℝ 2 (1 + 2) (fun _ ↦ (1 : Fin 2))) =
      -jellyfishFunctional topSplitting_2_2_1
        (TauCeti.tensorPowerBasis ℝ 2 (1 + 2) (fun _ ↦ (0 : Fin 2))) ∧
    jellyfishFunctional topSplitting_2_2_1
        (TauCeti.tensorPowerBasis ℝ 2 (1 + 2) (fun _ ↦ (0 : Fin 2))) ∈ ({1, -1} : Set ℝ) := by
  have hpart : fiberRestrictedSetPartition (fun _ : Fin (1 + 2) ↦ (0 : Fin 2)) =
      topSplitting_2_2_1.1 := by
    apply Subtype.ext
    decide
  have hmem := mem_snOrbit_fiberRestrictedSetPartition (fun _ : Fin (1 + 2) ↦ (0 : Fin 2))
  rw [hpart, mem_snOrbit_iff] at hmem
  obtain ⟨σ, hσ⟩ := hmem
  have h0 :
      jellyfishFunctional topSplitting_2_2_1
        (TauCeti.tensorPowerBasis ℝ 2 (1 + 2) (fun _ ↦ (0 : Fin 2))) =
      (Equiv.Perm.sign σ : ℝ) := by
    rw [← hσ, jellyfishFunctional_basis_comp_perm]
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have h1_eq : (τ * σ) ∘ canonicalTuple topSplitting_2_2_1.1 =
      fun _ : Fin (1 + 2) ↦ (1 : Fin 2) := by
    funext x
    have hx := congr_fun hσ x
    dsimp [Equiv.Perm.mul_apply] at hx ⊢
    rw [hx]
    decide
  have h1 :
      jellyfishFunctional topSplitting_2_2_1
        (TauCeti.tensorPowerBasis ℝ 2 (1 + 2) (fun _ ↦ (1 : Fin 2))) =
      (Equiv.Perm.sign (τ * σ) : ℝ) := by
    rw [← h1_eq, jellyfishFunctional_basis_comp_perm]
  have hsign_τ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap (by decide)
  rw [h0, h1, map_mul, hsign_τ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

/-- **Appendix A (equations (47)–(48))**: for $\pi = \{1, 2, 3\}$ and $n = 2$,
$f_\pi(e_{(1,1,1)}) = +1$ and $f_\pi(e_{(2,2,2)}) = -1$ (in 0-based indexing, on
$(0, 0, 0)$ and $(1, 1, 1)$). -/
theorem jellyfishFunctional_top_2_2_1_eq :
    jellyfishFunctional topSplitting_2_2_1
        (TauCeti.tensorPowerBasis ℝ 2 (1 + 2) (fun _ ↦ (0 : Fin 2))) = 1 ∧
      jellyfishFunctional topSplitting_2_2_1
        (TauCeti.tensorPowerBasis ℝ 2 (1 + 2) (fun _ ↦ (1 : Fin 2))) = -1 := by
  have hcan : canonicalTuple topSplitting_2_2_1.1 = fun _ : Fin (1 + 2) ↦ (0 : Fin 2) := by
    funext x
    have hcard : #topSplitting_2_2_1.1.1.parts = 1 := by decide
    have h0 : blockLabel topSplitting_2_2_1.1.1 x = ⟨0, by omega⟩ := by
      have hlt := (blockLabel topSplitting_2_2_1.1.1 x).2
      ext
      omega
    rw [canonicalTuple_apply, h0]
    rfl
  refine ⟨?_, ?_⟩
  · have h1 : (1 : Equiv.Perm (Fin 2)) ∘ canonicalTuple topSplitting_2_2_1.1 =
        fun _ : Fin (1 + 2) ↦ (0 : Fin 2) := by
      rw [hcan]
      rfl
    rw [← h1, jellyfishFunctional_basis_comp_perm, map_one, Units.val_one, Int.cast_one]
  · have h2 : Equiv.swap (0 : Fin 2) 1 ∘ canonicalTuple topSplitting_2_2_1.1 =
        fun _ : Fin (1 + 2) ↦ (1 : Fin 2) := by
      rw [hcan]
      decide
    rw [← h2, jellyfishFunctional_basis_comp_perm, Equiv.Perm.sign_swap (by decide),
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]

/-- **Appendix A (equation (42))**: any $f \in \mathrm{Hom}_{S_2}((\mathbb{R}^2)^{\otimes 2},
\mathbb{R}^2)$ has weight matrix entries symmetric under swapping $0 \leftrightarrow 1$. -/
theorem sn_2_2_1_matrix_symm
    (f : Representation.IntertwiningMap (tensorPowerSnRep 2 2) (tensorPowerSnRep 2 1))
    (I : Fin 1 → Fin 2) (J : Fin 2 → Fin 2) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ 2 2) (TauCeti.tensorPowerBasis ℝ 2 1)
        f.toLinearMap (Equiv.swap (0 : Fin 2) 1 ∘ I) (Equiv.swap (0 : Fin 2) 1 ∘ J) =
      LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ 2 2) (TauCeti.tensorPowerBasis ℝ 2 1)
        f.toLinearMap I J :=
  (toMatrix_snIntertwining_iff 2 2 1 f.toLinearMap).1 (fun σ ↦ f.isIntertwining' σ)
    (Equiv.swap 0 1) I J

/-- **Appendix A (equation (55))**: every $2 \times 4$ matrix $M$ defines an element of
$\mathrm{Hom}_{A_2}((\mathbb{R}^2)^{\otimes 2}, \mathbb{R}^2)$ (all $8$ parameters
$\lambda_1, \dots, \lambda_8$ are independent since $A_2 = \{1\}$). -/
noncomputable def an_2_2_1_arbitrary_matrix
    (M : Matrix (Fin 1 → Fin 2) (Fin 2 → Fin 2) ℝ) :
    Representation.IntertwiningMap (tensorPowerAnRep 2 2) (tensorPowerAnRep 2 1) where
  toLinearMap := Matrix.toLin (TauCeti.tensorPowerBasis ℝ 2 2) (TauCeti.tensorPowerBasis ℝ 2 1) M
  isIntertwining' :=
    (toMatrix_anIntertwining_iff 2 2 1 _).2 fun g I J ↦ by
      have hg1 : (g : Equiv.Perm (Fin 2)) = 1 := by
        have hmem := Equiv.Perm.mem_alternatingGroup.1 g.2
        revert g
        decide
      rw [hg1]
      rfl

/-- **Appendix A ($n = 3, k = 2, l = 1$)**: $\dim \mathrm{Hom}_{S_3}(
(\mathbb{R}^3)^{\otimes 2}, \mathbb{R}^3) = 5$. -/
theorem finrank_sn_3_2_1 :
    Module.finrank ℝ
      (Representation.IntertwiningMap (tensorPowerSnRep 3 2) (tensorPowerSnRep 3 1)) = 5 := by
  rw [finrank_snIntertwiningMap, restrictedBellNumber_def]
  decide

/-- **Appendix A ($n = 3, k = 2, l = 1$)**: $\dim \mathrm{Hom}_{A_3}(
(\mathbb{R}^3)^{\otimes 2}, \mathbb{R}^3) = 9$. -/
theorem finrank_an_3_2_1 :
    Module.finrank ℝ
      (Representation.IntertwiningMap (tensorPowerAnRep 3 2) (tensorPowerAnRep 3 1)) = 9 := by
  rw [finrank_anIntertwiningMap 3 2 1 (by decide), anHomDimension_def]
  decide

/-- **Appendix A ($n = 4, k = 2, l = 1$)**: $\dim \mathrm{Hom}_{S_4}(
(\mathbb{R}^4)^{\otimes 2}, \mathbb{R}^4) = 5$. -/
theorem finrank_sn_4_2_1 :
    Module.finrank ℝ
      (Representation.IntertwiningMap (tensorPowerSnRep 4 2) (tensorPowerSnRep 4 1)) = 5 := by
  rw [finrank_snIntertwiningMap, restrictedBellNumber_def]
  decide

/-- **Appendix A counterexample ($n = 4, k = 2, l = 1$)**:
$\dim \mathrm{Hom}_{A_4}((\mathbb{R}^4)^{\otimes 2}, \mathbb{R}^4) = 6 \ne 5$ because the
discrete partition $\{1 \mid 2 \mid 3\}$ has $3 = n - 1$ blocks and splits into two $A_4$-orbits. -/
theorem finrank_an_4_2_1 :
    Module.finrank ℝ
      (Representation.IntertwiningMap (tensorPowerAnRep 4 2) (tensorPowerAnRep 4 1)) = 6 := by
  rw [finrank_anIntertwiningMap 4 2 1 (by decide), anHomDimension_def]
  decide

/-- **Appendix A sharp threshold ($n \ge 5, k = 2, l = 1$)**: for all $n \ge 5$,
$\dim \mathrm{Hom}_{S_n}((\mathbb{R}^n)^{\otimes 2}, \mathbb{R}^n) =
\dim \mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes 2}, \mathbb{R}^n) = 5$. -/
theorem finrank_sn_an_ge_five_2_1 {n : ℕ} (hn : 5 ≤ n) :
    Module.finrank ℝ
        (Representation.IntertwiningMap (tensorPowerSnRep n 2) (tensorPowerSnRep n 1)) = 5 ∧
      Module.finrank ℝ
        (Representation.IntertwiningMap (tensorPowerAnRep n 2) (tensorPowerAnRep n 1)) = 5 := by
  have hstirl : ∀ t : ℕ, 4 ≤ t → (1 + 2).stirlingSecond t = 0 := by
    intro t ht
    exact Nat.stirlingSecond_eq_zero_of_lt (by omega)
  have hsum4 : ∀ m : ℕ, 4 ≤ m → ∑ t ∈ Finset.range m, (1 + 2).stirlingSecond t = 5 := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => decide
    | succ d ih =>
      rw [← add_assoc, Finset.sum_range_succ, ih (by omega), hstirl (4 + d) (by omega)]
  constructor
  · rw [finrank_snIntertwiningMap, restrictedBellNumber_def]
    exact hsum4 (n + 1) (by omega)
  · rw [finrank_anIntertwiningMap n 2 1 (by omega), anHomDimension_def,
      hsum4 (n - 1) (by omega), hstirl (n - 1) (by omega), hstirl n (by omega)]

/-- **Appendix A ($n \ge 5, k = 2, l = 1$)**: for all $n \ge 5$, every $A_n$-equivariant linear map
$(\mathbb{R}^n)^{\otimes 2} \to \mathbb{R}^n$ is already $S_n$-equivariant, so
$\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes 2}, \mathbb{R}^n) =
\mathrm{Hom}_{S_n}((\mathbb{R}^n)^{\otimes 2}, \mathbb{R}^n)$. -/
theorem anIntertwining_isSnEquivariant_ge_five_2_1 {n : ℕ} (hn : 5 ≤ n)
    (f : Representation.IntertwiningMap (tensorPowerAnRep n 2) (tensorPowerAnRep n 1))
    (σ : Equiv.Perm (Fin n)) :
    f.toLinearMap ∘ₗ tensorPowerSnRep n 2 σ = tensorPowerSnRep n 1 σ ∘ₗ f.toLinearMap := by
  rw [eq_sum_anBasisIntertwiner n 2 1 (by omega) f]
  classical
  have hidx : ∀ idx : AnBasisIndex (1 + 2) n,
      (anBasisIntertwiner idx).toLinearMap ∘ₗ tensorPowerSnRep n 2 σ =
        tensorPowerSnRep n 1 σ ∘ₗ (anBasisIntertwiner idx).toLinearMap := by
    intro idx
    rcases idx with π | ⟨π, b⟩
    · have h_eq : (anBasisIntertwiner (Sum.inl π)).toLinearMap =
          (snBasisIntertwiner (embedRestricted π)).toLinearMap := rfl
      rw [h_eq]
      exact (snBasisIntertwiner (embedRestricted π)).isIntertwining' σ
    · exfalso
      have hle : #π.1.1.parts ≤ 3 := by
        have hcard := π.1.1.card_parts_le_card
        simpa using hcard
      rcases π.2 with h1 | h2 <;> omega
  induction (Finset.univ : Finset (AnBasisIndex (1 + 2) n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Representation.IntertwiningMap.add_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_smul, LinearMap.add_comp, LinearMap.comp_add,
      LinearMap.smul_comp, LinearMap.comp_smul, hidx a, ih]

/-- **Boundary counterexample at $n = 1$ (Section 6 / Section 6.1)**: for $n = 1$,
$S_1 = A_1 = \{1\}$, so $\det \in \mathrm{Hom}_{S_1}((\mathbb{R}^1)^{\otimes 1},
(\mathbb{R}^1)^{\otimes 0})$ (contradicting the $n = 1$ case of Lemma 6.6) and
$O_\pi^- = \emptyset$ (contradicting the $n = 1$ case of Theorem 6.15 and Theorem 6.16). -/
theorem boundary_n_eq_one_counterexample :
    IsGroupInvariant (tensorPowerSnRep 1 1) (tensorDetMap 1) ∧
    ∀ (l k : ℕ) (π : SplittingSetPartition (l + k) 1), anOrbitMinus π = ∅ := by
  refine ⟨fun σ v ↦ ?_, fun l k π ↦ ?_⟩
  · have hσ : σ = 1 := Subsingleton.elim _ _
    rw [hσ, map_one, map_one, one_apply_eq_self, one_apply_eq_self]
  · ext u
    rw [anOrbitMinus_eq_anOddCosetOrbit, mem_anOddCosetOrbit_iff]
    simp only [Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro σ hsign _
    rw [Subsingleton.elim σ 1, map_one] at hsign
    contradiction

/-- **Boundary failure of linear independence at $n = 1$ (Section 6.1)**: for $n = 1$, every
split-minus basis matrix $X_\pi^-$ vanishes identically, so the spanning family
`anBasisIntertwiner` indexed by `AnBasisIndex (0 + 0) 1` has a zero element and is linearly
dependent. -/
theorem boundary_n_eq_one_basis_not_linearIndependent :
    (∀ (l k : ℕ) (π : SplittingSetPartition (l + k) 1),
      anSplitBasisMatrix π false = 0) ∧
    ¬ LinearIndependent ℝ
      (fun idx : AnBasisIndex (0 + 0) 1 ↦ anBasisIntertwiner (n := 1) (k := 0) (l := 0) idx) := by
  have hmat0 : ∀ (l k : ℕ) (π : SplittingSetPartition (l + k) 1),
      anSplitBasisMatrix π false = 0 := by
    intro l k π
    ext I J
    classical
    rw [anSplitBasisMatrix_apply]
    simp [boundary_n_eq_one_counterexample.2 l k π]
  refine ⟨hmat0, fun hli ↦ ?_⟩
  let π₀ : SplittingSetPartition (0 + 0) 1 := ⟨⟨⊥, by decide⟩, Or.inl (by decide)⟩
  have hzero : anBasisIntertwiner (n := 1) (k := 0) (l := 0) (Sum.inr (π₀, false)) = 0 := by
    apply Representation.IntertwiningMap.ext
    change Matrix.toLin (TauCeti.tensorPowerBasis ℝ 1 0) (TauCeti.tensorPowerBasis ℝ 1 0)
        (anSplitBasisMatrix π₀ false) = 0
    rw [hmat0 0 0 π₀, map_zero]
  exact hli.ne_zero (Sum.inr (π₀, false)) hzero

end Papers.arxiv_2301_10152
