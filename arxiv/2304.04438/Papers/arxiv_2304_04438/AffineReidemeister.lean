module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlotte Deconinck, Karel Dekimpe,
   "Nielsen numbers of affine n-valued maps on nilmanifolds", arXiv:2304.04438,
   https://arxiv.org/abs/2304.04438. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04438.FixedPointClasses
public import Papers.arxiv_2304_04438.NilmanifoldFiltration
public import Papers.arxiv_2304_04438.NilpotentReidemeister

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Section 5: Reidemeister Numbers of Affine $n$-Valued Maps on Nilmanifolds

Formalizes Section 5 (`main.tex`, lines 992–1202) of Charlotte
Deconinck and Karel Dekimpe, *Nielsen numbers of affine $n$-valued maps on nilmanifolds*
(`arXiv:2304.04438v1`):

1. Affine self-maps $x \mapsto g \varphi(x)$ of a Lie group $G$, the Section 5 **Definition**
   (`IsAffineNValuedMap`), and **Remark 5.1** (`isAffineBasicLifting_of_isAffineNValuedMap`,
   lifting independence).
2. **Lemma 5.3** (`deckFactorHom_eq_conj_affine`, `\label{phi_i conjugatie}`):
   $\phi_i(\gamma) = g_i \varphi_i(\gamma) g_i^{-1}$ for $\gamma \in S_i$, and identification of
   the unique smooth Mal'cev extension $\widetilde{\phi_i} : G \to G$ as $\mu(g_i) \circ \varphi_i$.
3. **Theorem 5.4** (`thm_differential_deckExtend_blockTriangular`): block-triangular matrix
   representation of $\phi_{i*}$ with respect to $A_{1,1}, \dots, A_{c, k_c}$ with rational
   diagonal blocks $M_1, \dots, M_c$.
4. **Theorem 5.5** (`thm_affine_reidemeisterNumber`, `\label{Formule Reidemeister}`):
   $R_i(f) = [N : S_i] \cdot |\det(I - \varphi_{i*})|_\infty$ and
   $R(f) = \sum_{i=1}^n |\det(I - \varphi_{i*})|_\infty$.
-/

@[expose] public section

open ContinuousMap ENNReal Filter Function Manifold Set TopologicalSpace Topology PaperLib.Topology
open CoveringOrbitConfigurationSpace
open scoped ContDiff Manifold Matrix Pointwise commutatorElement

namespace Papers.arxiv_2304_04438

/-! ### 1. Affine Maps of Lie Groups, Definition (Section 5), and Lifting Independence -/

section AffineDefinitions

/-- The affine self-map $x \mapsto g \varphi(x)$ of a group $G$ associated with $g \in G$ and an
endomorphism $\varphi \in \mathrm{End}(G)$ (`main.tex`, lines 1006–1008). -/
def lieAffineMap {G : Type*} [Group G] (g : G) (φ : G →* G) (x : G) : G :=
  g * φ x

@[simp] theorem lieAffineMap_apply {G : Type*} [Group G] (g : G) (φ : G →* G) (x : G) :
    lieAffineMap g φ x = g * φ x := rfl

theorem lieAffineMap_one {G : Type*} [Group G] (g : G) (φ : G →* G) :
    lieAffineMap g φ 1 = g := by simp [lieAffineMap]

/-- Uniqueness of the translational part $g \in G$ and endomorphism part $\varphi$ of an affine
map $x \mapsto g \varphi(x)$. -/
theorem lieAffineMap_eq_iff {G : Type*} [Group G] {g₁ g₂ : G} {φ₁ φ₂ : G →* G} :
    lieAffineMap g₁ φ₁ = lieAffineMap g₂ φ₂ ↔ g₁ = g₂ ∧ φ₁ = φ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hg, hφ⟩ ↦ by rw [hg, hφ]⟩
  have hg : g₁ = g₂ := by simpa using congrFun h 1
  subst hg
  exact ⟨rfl, MonoidHom.ext fun x ↦ mul_left_cancel (congrFun h x)⟩

/-- On a real Lie group $G$ modeled on $\mathbb{R}^d$, smoothness and continuity are equivalent
for group endomorphisms $\varphi : G \to* G$. -/
theorem contMDiff_iff_continuous_end (d : ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] (φ : G →* G) :
    ContMDiff (𝓡 d) (𝓡 d) ∞ φ ↔ Continuous φ :=
  ⟨ContMDiff.continuous, fun hφ ↦ LieGroup.contMDiff_of_continuous_hom (d₁ := d) (d₂ := d) φ hφ⟩

/-- A map $h : G \to G$ is an affine map of the Lie group $G$ if $h(x) = g \varphi(x)$ for some
$g \in G$ and smooth Lie-group endomorphism $\varphi : G \to G$ (`main.tex`, lines 1006–1008). -/
def IsLieGroupAffineMap (d : ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] (h : G → G) : Prop :=
  ∃ (g : G) (φ : G →* G), ContMDiff (𝓡 d) (𝓡 d) ∞ φ ∧ ∀ x : G, h x = g * φ x

theorem isLieGroupAffineMap_iff_continuous (d : ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] (h : G → G) :
    IsLieGroupAffineMap d h ↔ ∃ (g : G) (φ : G →* G), Continuous φ ∧ ∀ x : G, h x = g * φ x :=
  ⟨fun ⟨g, φ, hs, heq⟩ ↦ ⟨g, φ, hs.continuous, heq⟩,
    fun ⟨g, φ, hc, heq⟩ ↦ ⟨g, φ, (contMDiff_iff_continuous_end d φ).mpr hc, heq⟩⟩

/-- Composition of a Lie-group affine map on the left with a translation $x \mapsto \alpha x$ is
again a Lie-group affine map (`main.tex`, line 1015). -/
theorem IsLieGroupAffineMap.const_mul {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] {h : G → G}
    (hh : IsLieGroupAffineMap d h) (α : G) :
    IsLieGroupAffineMap d (fun x ↦ α * h x) := by
  obtain ⟨g, φ, hφ, heq⟩ := hh
  exact ⟨α * g, φ, hφ, fun x ↦ by dsimp only; rw [heq x, mul_assoc]⟩

/-- Euclidean specialization (`main.tex`, lines 1009–1010): on $G = \mathbb{R}^d$, every continuous
linear map $L$ and translation vector $v$ define a Lie-group affine map $x \mapsto v + L(x)$. -/
theorem isLieGroupAffineMap_euclidean_of_linear (d : ℕ)
    (v : EuclideanSpace ℝ (Fin d))
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsLieGroupAffineMap d (G := Multiplicative (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ Multiplicative.ofAdd (v + L (Multiplicative.toAdd x))) := by
  let φ : Multiplicative (EuclideanSpace ℝ (Fin d)) →* Multiplicative (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (L (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y ↦ by apply Multiplicative.toAdd.injective; simp [map_add] }
  have hφ_cont : Continuous φ := L.continuous_of_finiteDimensional
  exact (isLieGroupAffineMap_iff_continuous d _).mpr ⟨Multiplicative.ofAdd v, φ, hφ_cont,
    fun _ ↦ rfl⟩

/-- **Definition (Section 5)** (`main.tex`, lines 1011–1012, unnumbered): an $n$-valued map
$f : N \backslash G \to D_n(N \backslash G)$ is an *affine $n$-valued map* if it admits a basic
lifting $\bar{f}^* = (\bar{f}^*_1, \dots, \bar{f}^*_n) : G \to F_n(G, N)$ each of whose component
maps $\bar{f}^*_i : G \to G$ is an affine map of $G$. -/
def IsAffineNValuedMap (d : ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    (N : Subgroup G) {n : ℕ} (f : nValuedMap (NilmanifoldSpace N) n) : Prop :=
  ∃ (F : C(G, orbitConfigSpace (nilmanifoldProj N) n)),
    proj ∘ F = f ∘ nilmanifoldProj N ∧
      ∀ i : Fin n, IsLieGroupAffineMap d (fun x : G ↦ F x i)

/-- **Remark 5.1** (`main.tex`, lines 1014–1016): being an affine $n$-valued map is independent of
the chosen basic lifting $\bar{f}^*$: if $f$ is affine, then *every* basic lifting $F'$ of $f$ has
affine component maps $x \mapsto F'(x)_i$. -/
theorem isAffineBasicLifting_of_isAffineNValuedMap (d : ℕ) {G : Type*} [Group G]
    [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G]
    (N : Subgroup G) [DiscreteTopology N] {n : ℕ}
    {f : nValuedMap (NilmanifoldSpace N) n} (hf : IsAffineNValuedMap d N f)
    (F' : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF' : proj ∘ F' = f ∘ nilmanifoldProj N) (i : Fin n) :
    IsLieGroupAffineMap d (fun x : G ↦ F' x i) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  obtain ⟨F, hF, haff⟩ := hf
  have hp := nilmanifoldCovering N
  obtain ⟨⟨α, j⟩, hEq, -⟩ := existsUnique_liftFactor_eq_basic hp f F hF F' hF' i
  have hfun : (fun x : G ↦ F' x i) = fun x : G ↦ α.1 * F x j := by
    ext x; exact congrFun hEq x
  rw [hfun]
  exact (haff j).const_mul α.1

end AffineDefinitions

/-! ### 2. Lemma 5.3 (`\label{phi_i conjugatie}`), Orbit Invariance, and Theorem 5.4 -/

section OrbitAndConj

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [ConnectedSpace G] (N : Subgroup G) [DiscreteTopology N]

/-- **Orbit invariance of the linear/endomorphism part** (`main.tex`, lines 1197–1200 & Lemma 6.2):
if $\bar{f}^*_i = (g_i, \varphi_i)$ and $\bar{f}^*_j = (g_j, \varphi_j)$ belong to the same
$\sigma$-orbit (`(permOrbitSetoid (nilmanifoldCovering N) f F hF).r i j`), then $\varphi_i =
\varphi_j$. -/
theorem affine_endomorphism_eq_of_permOrbit {n : ℕ}
    (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    {i j : Fin n} {gᵢ gⱼ : G} {φᵢ φⱼ : G →* G}
    (hi : ∀ x : G, F x i = gᵢ * φᵢ x) (hj : ∀ x : G, F x j = gⱼ * φⱼ x)
    (horb : (permOrbitSetoid (nilmanifoldCovering N) f F hF).r i j) :
    φᵢ = φⱼ := by
  let hp := nilmanifoldCovering N
  obtain ⟨γ, hγ⟩ := (permOrbitSetoid_iff hp f F hF i j).mp horb
  have hinv : (deckPermHom hp f F hF γ)⁻¹ i = j := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact hγ.symm
  have heq : ∀ x : G, gᵢ * φᵢ (γ.1 * x) = (deckFactorMap hp f F hF i γ).1 * (gⱼ * φⱼ x) := by
    intro x
    have h1 := liftFactor_comp_deck hp f F hF i γ x
    simp only [liftFactorMap_apply, one_smul, hinv] at h1
    change F (γ.1 * x) i = (deckFactorMap hp f F hF i γ).1 * F x j at h1
    rwa [hi (γ.1 * x), hj x] at h1
  have h1 := heq 1
  simp only [mul_one, map_one] at h1
  ext x
  have hx := heq x
  rw [map_mul, ← mul_assoc, h1, mul_assoc] at hx
  exact mul_left_cancel (mul_left_cancel hx)

/-- **Lemma 5.3** (`arXiv:2304.04438v1`, `\label{phi_i conjugatie}`, p. 19): if
$\bar{f}^*_i(x) = g_i \varphi_i(x)$, then for every $\gamma \in S_i = \{\gamma \in N \mid
\sigma_\gamma(i) = i\}$, $\phi_i(\gamma) = g_i \varphi_i(\gamma) g_i^{-1}$. -/
theorem deckFactorHom_eq_conj_affine {n : ℕ}
    (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    (i : Fin n) {gᵢ : G} {φᵢ : G →* G} (hi : ∀ x : G, F x i = gᵢ * φᵢ x)
    (γ : sigmaStabilizer (nilmanifoldCovering N) f F hF i) :
    ((deckFactorHom (nilmanifoldCovering N) f F hF i γ) : G) = gᵢ * φᵢ γ.1.1 * gᵢ⁻¹ := by
  let hp := nilmanifoldCovering N
  have hperm : (deckPermHom hp f F hF γ.1)⁻¹ i = i := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact ((mem_sigmaStabilizer_iff hp f F hF i γ.1).mp γ.2).symm
  have h1 := liftFactor_comp_deck hp f F hF i γ.1 1
  simp only [liftFactorMap_apply, one_smul, hperm] at h1
  change F (γ.1.1 * 1) i = (deckFactorHom hp f F hF i γ).1 * F 1 i at h1
  rw [mul_one, hi γ.1.1, hi 1, map_one, mul_one] at h1
  exact eq_mul_inv_of_mul_eq h1.symm

end OrbitAndConj

/-- Stabilizer $S_i$ mapped into $G$ is a uniform lattice in $G$ (`main.tex`, line 1058). -/
theorem isUniformLattice_sigmaStabilizer (d : ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [ConnectedSpace G] (N : Subgroup G) [N.IsUniformLattice] {n : ℕ}
    (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N) (i : Fin n) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
    let hp := nilmanifoldCovering N
    ((sigmaStabilizer hp f F hF i).map N.subtype).IsUniformLattice := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let hp := nilmanifoldCovering N
  have _ : (sigmaStabilizer hp f F hF i).FiniteIndex := finiteIndex_sigmaStabilizer hp f F hF i
  exact isUniformLattice_of_finiteIndex d N (sigmaStabilizer hp f F hF i)

section Lemma53AndTheorem54

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
  [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] [SimplyConnectedSpace G] [Group.IsNilpotent G]

/-- The unique smooth Lie-group extension $\widetilde{\phi_i} : G \to G$ of $\phi_i : S_i \to N$
coincides with $\mu(g_i) \circ \varphi_i$ (`main.tex`, lines 1146–1149). -/
theorem malcevExtend_deckFactorHom_eq_conj_comp (N : Subgroup G) [N.IsUniformLattice] {n : ℕ}
    (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    (i : Fin n) {gᵢ : G} {φᵢ : G →* G} (hφᵢ : Continuous φᵢ)
    (hi : ∀ x : G, F x i = gᵢ * φᵢ x) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
    let hp := nilmanifoldCovering N
    let S := sigmaStabilizer hp f F hF i
    let H : Subgroup G := S.map N.subtype
    let _ : H.IsUniformLattice := isUniformLattice_sigmaStabilizer d N f F hF i
    let eHS : H ≃* S := (S.equivMapOfInjective N.subtype N.subtype_injective).symm
    malcevExtend d d H N ((deckFactorHom hp f F hF i).comp eHS.toMonoidHom) =
      (MulAut.conj gᵢ).toMonoidHom.comp φᵢ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let hp := nilmanifoldCovering N
  let S := sigmaStabilizer hp f F hF i
  let H : Subgroup G := S.map N.subtype
  let _ : H.IsUniformLattice := isUniformLattice_sigmaStabilizer d N f F hF i
  let eHS : H ≃* S := (S.equivMapOfInjective N.subtype N.subtype_injective).symm
  have hconj_cont : Continuous ((MulAut.conj gᵢ).toMonoidHom.comp φᵢ) :=
    ((continuous_const.mul continuous_id).mul continuous_const).comp hφᵢ
  refine (malcevExtend_unique d d H N ((deckFactorHom hp f F hF i).comp eHS.toMonoidHom)
    ((MulAut.conj gᵢ).toMonoidHom.comp φᵢ) hconj_cont fun x ↦ ?_).symm
  have heHS : (eHS x).1.1 = x.1 := by
    obtain ⟨s, rfl⟩ := eHS.symm.surjective x
    rw [eHS.apply_symm_apply]
    rfl
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    MulEquiv.coe_toMonoidHom, deckFactorHom_eq_conj_affine N f F hF i hi (eHS x), heHS]

/-- Order-preserving index equivalence `Fin (B.blockRank l) ≃ B.blockIdx l`. -/
def AdaptedMalcevData.blockFinEquiv {N : Subgroup G} (B : AdaptedMalcevData d G N) (l : ℕ) :
    Fin (B.blockRank l) ≃ B.blockIdx l where
  toFun j := ⟨⟨B.cut l + j.1, by
      have hj : j.1 < B.cut (l + 1) - B.cut l := j.2
      exact lt_of_lt_of_le (by omega) (B.cut_le (l + 1))⟩,
    Nat.le_add_right _ _, by
      dsimp only; have hj : j.1 < B.cut (l + 1) - B.cut l := j.2; omega⟩
  invFun r := ⟨r.1.1 - B.cut l, by
    rw [B.blockRank_def]; have := r.2.1; have := r.2.2; omega⟩
  left_inv j := Fin.ext (by dsimp only; omega)
  right_inv r := Subtype.ext (Fin.ext (by dsimp only; have := r.2.1; omega))

/-- Factor isomorphism `lcsFactor N l ≃* Multiplicative (Fin (B.blockRank l) → ℤ)` induced by an
adapted Mal'cev basis `B`. -/
noncomputable def AdaptedMalcevData.lcsFactorFinEquiv {N : Subgroup G}
    (B : AdaptedMalcevData d G N) {l : ℕ} (hl : 1 ≤ l) :
    lcsFactor N l ≃* Multiplicative (Fin (B.blockRank l) → ℤ) :=
  (B.lcsIsoFactorEquiv hl).trans
    { toFun := fun v ↦ Multiplicative.ofAdd fun j ↦ (Multiplicative.toAdd v) (B.blockFinEquiv l j)
      invFun := fun w ↦
        Multiplicative.ofAdd fun r ↦ (Multiplicative.toAdd w) ((B.blockFinEquiv l).symm r)
      left_inv := fun v ↦ Multiplicative.toAdd.injective (funext fun r ↦ by simp)
      right_inv := fun w ↦ Multiplicative.toAdd.injective (funext fun j ↦ by simp)
      map_mul' := fun _ _ ↦ rfl }

theorem AdaptedMalcevData.cut_eq_dim_of_nilpotencyClass_le {N : Subgroup G}
    (B : AdaptedMalcevData d G N) {c : ℕ} (hc : Group.nilpotencyClass N ≤ c) :
    B.cut (c + 1) = d := by
  let _ : IsMulTorsionFree N := PaperLib.LieGroup.isMulTorsionFree_of_isUniformLattice d G N
  have hbot : lcsIso N (c + 1) = ⊥ := lcsIsolator_eq_bot_of_nilpotencyClass_le hc
  by_contra hne
  have hlt : B.cut (c + 1) < d := lt_of_le_of_ne (B.cut_le (c + 1)) hne
  let r₀ : Fin d := ⟨B.cut (c + 1), hlt⟩
  have hmem : B.latticeGen r₀ ∈ lcsIso N (c + 1) := by
    rw [B.lcsIso_eq_malcevSubgroup (c + 1)]
    exact Group.a_mem_malcevSubgroup B.latticeGen (le_rfl : B.cut (c + 1) ≤ r₀.1)
  rw [hbot, Subgroup.mem_bot] at hmem
  have h1 : (B.latticeGen r₀ : G) = 1 := congrArg Subtype.val hmem
  have h0 : B.basis r₀ = 0 := by
    have hlog := congrArg (lieLog d G) h1
    have h1_log : lieLog d G (1 : G) = 0 := by rw [← lieExp_zero (I := 𝓡 d), lieLog_lieExp]
    simpa [B.lieLog_latticeGen, B.lieGen_def, h1_log] using hlog
  exact B.basis.ne_zero r₀ h0

/-- **Theorem 5.4** (`arXiv:2304.04438v1`, pp. 19–20): for any finite-index subgroup $H \le_f N$,
homomorphism $\phi : H \to N$, and its continuous Mal'cev extension $\Phi : G \to G$, the matrix
of $\Phi_*$ with respect to $A_{1,1}, \dots, A_{c, k_c}$ is block lower-triangular (entries vanish
whenever row block $<$ column block) and its $l$-th diagonal block coincides with the unique
rational matrix $M_l \in \mathbb{Q}^{k_l \times k_l}$ of the induced factor morphism
$\phi_l : H_l N_{l+1} / N_{l+1} \to N_l / N_{l+1}$. -/
theorem thm_differential_deckExtend_blockTriangular {N : Subgroup G} [N.IsUniformLattice]
    (B : AdaptedMalcevData d G N) {H : Subgroup N} [H.FiniteIndex] (ϕ : H →* N)
    (Φ : G →* G) (hΦ : Continuous Φ) (hΦ_ext : ∀ x : H, Φ x.1.1 = (ϕ x).1) :
    let _ : Group.FG N := PaperLib.LieGroup.fg_of_isUniformLattice d G N
    (∀ {p q : ℕ}, p < q → ∀ (r : B.blockIdx p) (a : B.blockIdx q),
      B.basis.repr (LieGroup.differentialEnd Φ hΦ (B.basis a.1)) r.1 = 0) ∧
    (∀ (l : ℕ) (hl : 1 ≤ l),
      let _ : NeZero l := ⟨Nat.ne_of_gt hl⟩
      ∃! M : Matrix (Fin (B.blockRank l)) (Fin (B.blockRank l)) ℚ,
        (∀ x : lcsSubfactor H l,
          (fun j ↦ (Multiplicative.toAdd ((B.lcsFactorFinEquiv hl) (lcsInducedHom ϕ l x)) j : ℚ)) =
            M *ᵥ (fun j ↦ (Multiplicative.toAdd ((B.lcsFactorFinEquiv hl) x.1) j : ℚ))) ∧
        (∀ j₁ j₂ : Fin (B.blockRank l),
          B.inducedBlockMatrix Φ hΦ l (B.blockFinEquiv l j₁) (B.blockFinEquiv l j₂) =
            (M j₁ j₂ : ℝ))) := by
  let _ : Group.FG N := PaperLib.LieGroup.fg_of_isUniformLattice d G N
  refine ⟨fun {p q} hpq r a ↦ ?_, fun l hl ↦ ?_⟩
  · have hcut : B.cut (p + 1) ≤ B.cut q := B.cut_mono hpq
    exact LieGroup.differentialEnd_repr_eq_zero_of_lt B.basis Φ hΦ (B.adapt q) a.2.1
      (lt_of_lt_of_le r.2.2 hcut)
  · have : NeZero l := ⟨Nat.ne_of_gt hl⟩
    obtain ⟨M, ⟨hM_act, -⟩, hM_uniq⟩ :=
      existsUnique_lcsMatrix_and_reidemeisterNumber ϕ (B.lcsFactorFinEquiv hl)
    have hM_blk : ∀ j₁ j₂ : Fin (B.blockRank l),
        B.inducedBlockMatrix Φ hΦ l (B.blockFinEquiv l j₁) (B.blockFinEquiv l j₂) =
          (M j₁ j₂ : ℝ) := by
      intro j₁ j₂
      let r := B.blockFinEquiv l j₁
      let a := B.blockFinEquiv l j₂
      let K := H.normalCore
      have hfin_K : Finite (N ⧸ K) := by
        rw [show K = (MulAction.toPermHom N (N ⧸ H)).ker from Subgroup.normalCore_eq_ker H]
        exact Finite.of_injective _ (QuotientGroup.kerLift_injective _)
      let m : ℕ := Nat.card (N ⧸ K)
      have hm_pos : 0 < m := Nat.card_pos
      have hm_H : (B.latticeGen a.1) ^ m ∈ H := by
        refine H.normalCore_le ?_
        have _ : Fintype (N ⧸ K) := Fintype.ofFinite (N ⧸ K)
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow,
          show m = Fintype.card (N ⧸ K) from Nat.card_eq_fintype_card, pow_card_eq_one]
      have ha_Nl : B.latticeGen a.1 ∈ lcsIso N l := by
        rw [B.lcsIso_eq_malcevSubgroup l]
        exact Group.a_mem_malcevSubgroup B.latticeGen a.2.1
      have hm_Nl : (B.latticeGen a.1) ^ m ∈ lcsIso N l := pow_mem ha_Nl m
      let γH : H := ⟨(B.latticeGen a.1) ^ m, hm_H⟩
      have hγ_Hl : γH ∈ lcsIsolator H l := by
        rw [lcsIsolator_subgroup_eq_subgroupOf H l]; exact hm_Nl
      let π := QuotientGroup.mk' ((lcsIsolator N (l + 1)).subgroupOf (lcsIsolator N l))
      let u : lcsSubfactor H l :=
        ⟨π ⟨γH.1, hm_Nl⟩, Subgroup.mem_map_of_mem _ (Subgroup.mem_sup_left ⟨γH, hγ_Hl, rfl⟩)⟩
      have hcoords_pow : ∀ b : B.blockIdx l,
          B.isMalcevBasis.coords ((B.latticeGen a.1) ^ m) b.1 = if b = a then (m : ℤ) else 0 := by
        intro b
        have haG : (B.latticeGen a.1 : G) ∈ lcsGroup G l := by
          have hm1 : (B.latticeGen a.1 : G) ∈ N ⊓ lcsGroup G l := by
            rw [← B.isolator_eq l]; exact Subgroup.mem_map_of_mem N.subtype ha_Nl
          exact hm1.2
        have hpow_psi : ∀ n : ℕ,
            B.coordPsi ((B.latticeGen a.1 : G) ^ n) b.1 =
              (n : ℝ) * B.coordPsi (B.latticeGen a.1 : G) b.1 := by
          intro n; induction n with
          | zero =>
            rw [pow_zero, Nat.cast_zero, zero_mul, ← QuotientGroup.malcevCoordInv_zero B.basis,
              B.coordPsi_malcevCoordInv, Pi.zero_apply]
          | succ n ihn =>
            rw [pow_succ, B.coordPsi_mul_of_mem_lcs hl (pow_mem haG n) haG b, ihn]
            push_cast; ring
        have hgen_coord : B.isMalcevBasis.coords (B.latticeGen a.1) b.1 =
            if b = a then 1 else 0 := by
          have hsingle : B.latticeGen a.1 =
              Group.malcevProd B.latticeGen (fun j ↦ if a.1 = j then (1 : ℤ) else 0) := by
            rw [Group.malcevProd_single, zpow_one]
          rw [hsingle, B.isMalcevBasis.coords_malcevProd]
          by_cases hba : b = a
          · subst hba; simp
          · simp [hba, show a.1 ≠ b.1 from fun h ↦ hba (Subtype.ext h.symm)]
        apply Int.cast_injective (α := ℝ)
        rw [B.coords_eq_coordPsi, Subgroup.coe_pow, hpow_psi m, ← B.coords_eq_coordPsi,
          hgen_coord]
        by_cases hba : b = a <;> simp [hba]
      have hu_vec : (fun j ↦ (Multiplicative.toAdd ((B.lcsFactorFinEquiv hl) u.1) j : ℚ)) =
          Pi.single j₂ (m : ℚ) := by
        ext j
        change (B.isMalcevBasis.coords ((B.latticeGen a.1) ^ m) (B.blockFinEquiv l j).1 : ℚ) = _
        rw [hcoords_pow (B.blockFinEquiv l j)]
        by_cases hj : j = j₂
        · subst hj; simp [a]
        · simp [hj, a, (B.blockFinEquiv l).injective.ne hj]
      have hact := congrFun (hM_act u) j₁
      rw [hu_vec, lcsInducedHom_mk ϕ l γH hγ_Hl] at hact
      have hmul_single : (M *ᵥ Pi.single j₂ (m : ℚ)) j₁ = M j₁ j₂ * (m : ℚ) := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hmul_single] at hact
      have hact_R : (B.isMalcevBasis.coords (ϕ γH) r.1 : ℝ) = (M j₁ j₂ : ℝ) * (m : ℝ) := by
        exact_mod_cast hact
      have hmat_R := B.inducedBlockMatrix_eq_lcsIsoFactorMap Φ hΦ hl ⟨γH.1, hm_Nl⟩ r
      have hsum_R : (∑ b : B.blockIdx l, B.inducedBlockMatrix Φ hΦ l r b *
          (B.isMalcevBasis.coords (⟨γH.1, hm_Nl⟩ : lcsIso N l) b.1 : ℝ)) =
          B.inducedBlockMatrix Φ hΦ l r a * (m : ℝ) := by
        rw [Finset.sum_eq_single a]
        · change _ * (B.isMalcevBasis.coords ((B.latticeGen a.1) ^ m) a.1 : ℝ) = _
          rw [hcoords_pow a]; simp only [↓reduceIte, Int.cast_natCast]
        · intro b _ hba
          change _ * (B.isMalcevBasis.coords ((B.latticeGen a.1) ^ m) b.1 : ℝ) = 0
          rw [hcoords_pow b]; simp only [hba, ↓reduceIte, Int.cast_zero, mul_zero]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hΦ_γ : B.coordPsi (Φ γH.1.1) r.1 = (B.isMalcevBasis.coords (ϕ γH) r.1 : ℝ) := by
        rw [hΦ_ext γH, ← B.coords_eq_coordPsi]
      rw [hsum_R, hΦ_γ, hact_R] at hmat_R
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      exact mul_right_cancel₀ hm_ne hmat_R.symm
    refine ⟨M, ⟨hM_act, hM_blk⟩, fun M' ⟨hM'_act, _⟩ ↦ ?_⟩
    obtain ⟨_, ⟨_, _⟩, -⟩ := existsUnique_lcsMatrix_and_reidemeisterNumber ϕ
      (B.lcsFactorFinEquiv hl)
    have hM'_eq : M' = M := by
      let e := B.lcsFactorFinEquiv hl
      let _ : CommGroup (lcsFactor N l) :=
        { (inferInstance : Group (lcsFactor N l)) with
          mul_comm := fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm]) }
      let eAdd : Additive (lcsFactor N l) ≃+ (Fin (B.blockRank l) → ℤ) :=
        { toFun := fun x ↦ Multiplicative.toAdd (e (Additive.toMul x))
          invFun := fun v ↦ Additive.ofMul (e.symm (Multiplicative.ofAdd v))
          left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp
          map_add' := fun x y ↦ by
            change Multiplicative.toAdd (e (Additive.toMul x * Additive.toMul y)) = _
            rw [map_mul]; rfl }
      let L : AddSubgroup (Additive (lcsFactor N l)) := Subgroup.toAddSubgroup (lcsSubfactor H l)
      have : L.FiniteIndex :=
        ⟨(Subgroup.FiniteIndex.index_ne_zero : (lcsSubfactor H l).index ≠ 0)⟩
      let ψ : L →+ Additive (lcsFactor N l) :=
        { toFun := fun x ↦ Additive.ofMul (lcsInducedHom ϕ l ⟨Additive.toMul x.1, x.2⟩)
          map_zero' := by
            change Additive.ofMul (lcsInducedHom ϕ l 1) = Additive.ofMul 1; rw [map_one]
          map_add' := fun x y ↦
            (lcsInducedHom ϕ l).map_mul ⟨Additive.toMul x.1, x.2⟩ ⟨Additive.toMul y.1, y.2⟩ }
      have hR_eq : Group.reidemeisterNumber (lcsInducedHom ϕ l) = AddGroup.reidemeisterNumber ψ :=
        Group.reidemeisterNumber_congr_multiplicative
          (MulEquiv.refl _) (MulEquiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      have hAbM' := (Group.reidemeisterNumber_addSubgroupHom_eq eAdd L ψ M' hM'_act).1
      rw [← hR_eq] at hAbM'
      exact hM_uniq M' ⟨hM'_act, hAbM'⟩
    exact hM'_eq

end Lemma53AndTheorem54

/-! ### 3. Block-Determinant Product Identity and Theorem 5.5 (`\label{Formule Reidemeister}`) -/

section Theorem55

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
  [LieGroup (𝓡 d) ∞ G] [ConnectedSpace G] [SimplyConnectedSpace G] [Group.IsNilpotent G]

/-- Conjugate endomorphisms $\mu(g) \circ \varphi$ and $\varphi$ induce identical diagonal block
matrices $M_l$ on $\gamma_l(\mathfrak{g}) / \gamma_{l+1}(\mathfrak{g})$ (`main.tex`, lines
1150–1179). -/
theorem inducedBlockMatrix_conj_comp_eq {N : Subgroup G} (B : AdaptedMalcevData d G N)
    (g : G) (φ : G →* G) (hφ : Continuous φ)
    (hconjφ : Continuous ((MulAut.conj g).toMonoidHom.comp φ))
    (l : ℕ) :
    B.inducedBlockMatrix ((MulAut.conj g).toMonoidHom.comp φ) hconjφ l =
      B.inducedBlockMatrix φ hφ l := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have hconj : Continuous ((MulAut.conj g).toMonoidHom : G → G) :=
    (continuous_const.mul continuous_id).mul continuous_const
  ext r a
  simp only [AdaptedMalcevData.inducedBlockMatrix_apply]
  rw [LieGroup.differentialEnd_comp φ hφ (MulAut.conj g).toMonoidHom hconj hconjφ,
    LieHom.comp_apply]
  have ha_mem : B.basis a.1 ∈ lieAlgebraLCS d G l := by
    rw [← LieSubmodule.mem_toSubmodule, B.adapt l]
    exact QuotientGroup.basis_mem_malcevTailSpan B.basis a.2.1
  have hφa_mem : LieGroup.differentialEnd φ hφ (B.basis a.1) ∈ lieAlgebraLCS d G l :=
    LieGroup.differentialEnd_mem_lowerCentralFiltration φ hφ l ha_mem
  have hsub := LieGroup.differentialEnd_conj_sub_mem_lowerCentralFiltration g hconj l hφa_mem
  rw [← LieSubmodule.mem_toSubmodule, B.adapt (l + 1),
    LieGroup.mem_malcevTailSpan_iff_repr] at hsub
  have h0 := hsub r.1 r.2.2
  rwa [map_sub, Finsupp.sub_apply, sub_eq_zero] at h0

/-- Product-of-blocks determinant formula for `id - φ_*`: for any $c \ge 1$ with
$\mathrm{nilpotencyClass}(N) \le c$,
$\det(\mathrm{id}_{\mathfrak{g}} - \varphi_*) = \prod_{s \in \mathrm{Fin}\,c} \det(I_{k_{s+1}} -
M_{s+1})$. -/
theorem det_one_sub_differentialEnd_eq_prod_blocks {N : Subgroup G}
    (B : AdaptedMalcevData d G N) (φ : G →* G) (hφ : Continuous φ) {c : ℕ} (hc_pos : 1 ≤ c)
    (hc : Group.nilpotencyClass N ≤ c) :
    LinearMap.det (LinearMap.id - (LieGroup.differentialEnd (d := d) φ hφ).toLinearMap) =
      ∏ s : Fin c, Matrix.det (1 - B.inducedBlockMatrix φ hφ (s.1 + 1)) := by
  classical
  have hcut1 : B.cut 1 = 0 := B.cut_one
  have hcut_top : B.cut (c + 1) = d := B.cut_eq_dim_of_nilpotencyClass_le hc
  let L := (LieGroup.differentialEnd (d := d) φ hφ).toLinearMap
  let T := LinearMap.id - L
  rw [← LinearMap.det_toMatrix B.basis T]
  let A : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix B.basis B.basis T
  have hblk_ex : ∀ r : Fin d, ∃ s : Fin c, B.cut (s.1 + 1) ≤ r.1 ∧ r.1 < B.cut (s.1 + 2) := by
    intro r
    let S := (Finset.Icc 1 c).filter (fun l ↦ B.cut l ≤ r.1)
    have h1 : 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, hc_pos⟩, by rw [hcut1]; exact Nat.zero_le _⟩
    let l := S.max' ⟨1, h1⟩
    have hl_mem := Finset.max'_mem S ⟨1, h1⟩
    have hl_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hl_mem).1
    have hl_le : B.cut l ≤ r.1 := (Finset.mem_filter.mp hl_mem).2
    have hlt_next : r.1 < B.cut (l + 1) := by
      rcases eq_or_lt_of_le hl_Icc.2 with heq_c | hlt_c
      · dsimp only [l]; rw [heq_c, hcut_top]; exact r.2
      · by_contra hge
        exact absurd (Finset.le_max' S (l + 1) (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, not_lt.mp hge⟩)) (Nat.not_succ_le_self l)
    have hl1 : l - 1 + 1 = l := Nat.sub_add_cancel hl_Icc.1
    have hl2 : l - 1 + 2 = l + 1 := by omega
    exact ⟨⟨l - 1, by omega⟩, by dsimp only; rwa [hl1], by dsimp only; rwa [hl2]⟩
  choose blk hblk using hblk_ex
  have hblk_uniq : ∀ (r : Fin d) (s : Fin c),
      B.cut (s.1 + 1) ≤ r.1 ∧ r.1 < B.cut (s.1 + 2) → blk r = s := by
    intro r s hs
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := B.cut_mono (show (blk r).1 + 2 ≤ s.1 + 1 by change (blk r).1 < s.1 at hlt; omega)
      have := (hblk r).2; have := hs.1; omega
    · have hle := B.cut_mono (show s.1 + 2 ≤ (blk r).1 + 1 by change s.1 < (blk r).1 at hgt; omega)
      have := hs.2; have := (hblk r).1; omega
  have hA_apply : ∀ r a : Fin d,
      A r a = (if r = a then (1 : ℝ) else 0) -
        B.basis.repr (LieGroup.differentialEnd φ hφ (B.basis a)) r := fun r a ↦ by
    dsimp only [A, T, L]
    rw [LinearMap.toMatrix_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      Finsupp.sub_apply, B.basis.repr_self, Finsupp.single_apply]
    by_cases h : a = r
    · subst h; simp
    · simp [h, Ne.symm h]
  have hbt : Aᵀ.BlockTriangular blk := by
    intro r a hra
    rw [Matrix.transpose_apply, hA_apply]
    have hne : a ≠ r := fun h ↦ by subst h; exact lt_irrefl _ hra
    have ha_lt : a.1 < B.cut ((blk r).1 + 1) :=
      lt_of_lt_of_le (hblk a).2 (B.cut_mono (by change (blk a).1 < (blk r).1 at hra; omega))
    have h0 := LieGroup.differentialEnd_repr_eq_zero_of_lt B.basis φ hφ
      (B.adapt ((blk r).1 + 1)) (hblk r).1 ha_lt
    simp [hne, h0]
  rw [← Matrix.det_transpose A, hbt.det_fintype]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  let e_s : {r : Fin d // blk r = s} ≃ B.blockIdx (s.1 + 1) :=
    { toFun := fun r ↦ ⟨r.1, by have h := hblk r.1; rwa [r.2] at h⟩
      invFun := fun b ↦ ⟨b.1, hblk_uniq b.1 s b.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Matrix.det_transpose (1 - B.inducedBlockMatrix φ hφ (s.1 + 1)),
    ← Matrix.det_reindex_self e_s.symm]
  congr 1; ext r a
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.one_apply, hA_apply, AdaptedMalcevData.inducedBlockMatrix_apply]
  by_cases h : r = a
  · subst h; simp only [↓reduceIte]; rfl
  · have h1 : a.1 ≠ r.1 := fun hv ↦ h (Subtype.ext hv.symm)
    have h2 : e_s a ≠ e_s r := e_s.injective.ne (Ne.symm h)
    simp only [h1, h2, ↓reduceIte]; rfl

/-- **Theorem 5.5** (`arXiv:2304.04438v1`, `\label{Formule Reidemeister}`, pp. 20–21): for any
affine $n$-valued map $f : N \backslash G \to D_n(N \backslash G)$ with basic lifting
$\bar{f}^* = ((g_1, \varphi_1), \dots, (g_n, \varphi_n))$,
1. $R_i(f) = [N : S_i] \cdot |\det(I - \varphi_{i*})|_\infty$ for every $i \in \{1, \dots, n\}$,
2. $R(f) = \sum_{i=1}^n |\det(I - \varphi_{i*})|_\infty$. -/
theorem thm_affine_reidemeisterNumber (N : Subgroup G) [N.IsUniformLattice] {n : ℕ}
    (f : nValuedMap (NilmanifoldSpace N) n)
    (F : C(G, orbitConfigSpace (nilmanifoldProj N) n))
    (hF : proj ∘ F = f ∘ nilmanifoldProj N)
    (g : Fin n → G) (φ : Fin n → (G →* G)) (hφ : ∀ i, Continuous (φ i))
    (hF_aff : ∀ (i : Fin n) (x : G), F x i = g i * φ i x) :
    let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
    let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
    let hp := nilmanifoldCovering N
    (∀ i : Fin n,
      (Group.reidemeisterNumber (deckFactorHom hp f F hF i)).toENNReal =
        ((sigmaStabilizer hp f F hF i).index : ℝ≥0∞) *
          Group.ennrealAbsInf (LinearMap.det
            (LinearMap.id - (LieGroup.differentialEnd (d := d) (φ i) (hφ i)).toLinearMap))) ∧
    (reidemeisterNumber hp f).toENNReal =
      ∑ i : Fin n, Group.ennrealAbsInf (LinearMap.det
        (LinearMap.id - (LieGroup.differentialEnd (d := d) (φ i) (hφ i)).toLinearMap)) := by
  classical
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : MetricSpace (NilmanifoldSpace N) := metrizableSpaceMetric (NilmanifoldSpace N)
  let hp := nilmanifoldCovering N
  let _ : Group.FG N := PaperLib.LieGroup.fg_of_isUniformLattice d G N
  let _ : IsMulTorsionFree N := PaperLib.LieGroup.isMulTorsionFree_of_isUniformLattice d G N
  obtain ⟨B⟩ := exists_adaptedMalcevData d G N
  let c := posNilpotencyClass N
  have hc_pos : 1 ≤ c := le_max_left 1 _
  have hc_le : Group.nilpotencyClass N ≤ c := le_max_right 1 _
  have hpart1 : ∀ i : Fin n,
      (Group.reidemeisterNumber (deckFactorHom hp f F hF i)).toENNReal =
        ((sigmaStabilizer hp f F hF i).index : ℝ≥0∞) *
          Group.ennrealAbsInf (LinearMap.det
            (LinearMap.id - (LieGroup.differentialEnd (d := d) (φ i) (hφ i)).toLinearMap)) := by
    intro i
    let S := sigmaStabilizer hp f F hF i
    have _ : S.FiniteIndex := finiteIndex_sigmaStabilizer hp f F hF i
    let ϕ := deckFactorHom hp f F hF i
    let Φ : G →* G := (MulAut.conj (g i)).toMonoidHom.comp (φ i)
    have hΦ : Continuous Φ :=
      ((continuous_const.mul continuous_id).mul continuous_const).comp (hφ i)
    have hΦ_ext : ∀ x : S, Φ x.1.1 = (ϕ x).1 := fun x ↦
      (deckFactorHom_eq_conj_affine N f F hF i (hF_aff i) x).symm
    have hbt := (thm_differential_deckExtend_blockTriangular B ϕ Φ hΦ hΦ_ext).2
    choose M hM_spec _ using fun s : Fin c ↦ hbt (s.1 + 1) (Nat.succ_pos s.1)
    have hR := reidemeisterNumber_eq_index_mul_ennrealAbsInf_det ϕ hc_le
      (fun s : Fin c ↦ B.blockRank (s.1 + 1))
      (fun s : Fin c ↦ B.lcsFactorFinEquiv (Nat.succ_pos s.1)) M (fun s ↦ (hM_spec s).1)
    rw [hR]; congr 2
    rw [det_one_sub_differentialEnd_eq_prod_blocks B (φ i) (hφ i) hc_pos hc_le]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [← Matrix.det_reindex_self (B.blockFinEquiv (s.1 + 1)).symm]
    congr 1; ext j₁ j₂
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply, eq_ratCast,
      Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
    have hconj_blk := congrFun (congrFun
      (inducedBlockMatrix_conj_comp_eq B (g i) (φ i) (hφ i) hΦ (s.1 + 1))
      (B.blockFinEquiv (s.1 + 1) j₁)) (B.blockFinEquiv (s.1 + 1) j₂)
    rw [← (hM_spec s).2 j₁ j₂, hconj_blk]
    by_cases hj : j₁ = j₂
    · subst hj; simp
    · simp [hj, (B.blockFinEquiv (s.1 + 1)).injective.ne hj]
  refine ⟨hpart1, ?_⟩
  let Q := Quotient (permOrbitSetoid hp f F hF)
  have _ : Finite Q := Quotient.finite _
  cases nonempty_fintype Q
  let r := Fintype.card Q
  let eqQ : Fin r ≃ Q := (Fintype.equivFin Q).symm
  let t : Fin r → Fin n := fun k ↦ (eqQ k).out
  have ht_mk : ∀ k : Fin r, Quotient.mk (permOrbitSetoid hp f F hF) (t k) = eqQ k :=
    fun k ↦ Quotient.out_eq (eqQ k)
  have ht_bij : Function.Bijective
      (fun k : Fin r ↦ Quotient.mk (permOrbitSetoid hp f F hF) (t k)) := by
    simpa only [ht_mk] using eqQ.bijective
  have htoENN_sum : ∀ (s : Finset (Fin r)) (g_fn : Fin r → ℕ∞),
      (∑ k ∈ s, g_fn k).toENNReal = ∑ k ∈ s, (g_fn k).toENNReal := fun s g_fn ↦ by
    classical
    induction s using Finset.induction with
    | empty => exact ENat.toENNReal_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ENat.toENNReal_add, ih]
  rw [reidemeisterNumber_eq_sum_transversal hp f F hF t ht_bij, htoENN_sum]
  simp_rw [hpart1]
  let term : Fin n → ℝ≥0∞ := fun i ↦ Group.ennrealAbsInf (LinearMap.det
    (LinearMap.id - (LieGroup.differentialEnd (d := d) (φ i) (hφ i)).toLinearMap))
  have hfiber_sum : ∑ i : Fin n, term i =
      ∑ k : Fin r, ∑ i ∈ Finset.univ.filter
        (fun j : Fin n ↦ (permOrbitSetoid hp f F hF).r j (t k)), term i := by
    symm
    refine Finset.sum_biUnion ?_ |>.symm.trans ?_
    · intro k₁ _ k₂ _ hne s hs₁ hs₂ j hj
      have h1 := (Finset.mem_filter.mp (hs₁ hj)).2
      have h2 := (Finset.mem_filter.mp (hs₂ hj)).2
      exact False.elim (hne (ht_bij.1 (Quotient.sound
        ((permOrbitSetoid hp f F hF).trans ((permOrbitSetoid hp f F hF).symm h1) h2))))
    · congr 1; ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      obtain ⟨k, hk⟩ := ht_bij.2 (Quotient.mk (permOrbitSetoid hp f F hF) j)
      exact ⟨k, Quotient.exact hk.symm⟩
  rw [hfiber_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiff_eq : ∀ (φ₁ φ₂ : G →* G) (h₁ : Continuous φ₁) (h₂ : Continuous φ₂),
      φ₁ = φ₂ → LieGroup.differentialEnd (d := d) φ₁ h₁ = LieGroup.differentialEnd (d := d) φ₂ h₂ :=
    fun _ _ _ _ h ↦ by subst h; rfl
  have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ (permOrbitSetoid hp f F hF).r j (t k)),
      term j = term (t k) := by
    intro j hj
    have hrel := (Finset.mem_filter.mp hj).2
    have hφ_eq : φ j = φ (t k) :=
      affine_endomorphism_eq_of_permOrbit N f F hF (hF_aff j) (hF_aff (t k)) hrel
    dsimp only [term]
    rw [hdiff_eq (φ j) (φ (t k)) (hφ j) (hφ (t k)) hφ_eq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [index_sigmaStabilizer_eq_card_orbit hp f F hF (t k), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end Theorem55

end Papers.arxiv_2304_04438
