module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Gholami, Yousef Zamani,
   "Cartesian symmetry classes associated with certain subgroups of S_m", arXiv:2304.13990,
   https://arxiv.org/abs/2304.13990. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RepresentationTheory.Character

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Cartesian Symmetry Classes: Foundations and Inner Product Formulas

Foundational definitions and preliminaries for Cartesian symmetry classes associated with subgroups
`G ≤ Equiv.Perm α` and complex irreducible characters `χ : G → ℂ`, following Section 1 of
Gholami and Zamani (`arXiv:2304.13990`).

## Main declarations

- `CartesianSpace`: the $L^2$ Cartesian product space `PiLp 2 (fun _ : α ↦ V)`.
- `stdBasisVec` and `stdBasisVecOrthonormalBasis`: the induced orthonormal basis $\{f_{ij}\}$ of
  `CartesianSpace α V` from an orthonormal basis $\{f_i\}$ of `V`.
- `cartesianPermOp`: the unitary permutation representation `Q(τ)` on `CartesianSpace α V`.
- `IsIrreducibleCharacter` and `charInner`: complex irreducible characters and character inner
  product $[\chi, \psi]_G$.
- `cartesianSymmetrizer` and `cartesianSymmetryClass`: the orthogonal projection
  $C_\chi = \frac{\chi(1)}{|G|} \sum_{\tau \in G} \chi(\tau) Q(\tau)$ and its range $V^\chi(G)$.
- `inner_symmBasisVec_of_smul` and `norm_sq_symmBasisVec`: inner products and squared norms of
  standard $\chi$-symmetrized vectors $f_{ij}^\chi = C_\chi(f_{ij})$.

## Source correspondence

- Section 1 (`Cartesian_Symmetry_Classes_1402_09_10.tex`, lines 78–146): definitions of
  $\times^m V$, $f_{ij}$, $Q(\tau)$, $C_\lambda$, $V^\lambda(G)$, $f_{ij}^\lambda$, Theorem 1.1,
  and Equation (1).
-/

@[expose] public section

namespace Papers.arxiv_2304_13990

open scoped InnerProductSpace BigOperators Matrix

noncomputable section

/-! ### Cartesian Inner Product Space and Standard Basis -/

/-- The Cartesian product space $\times^\alpha V$ equipped with the induced $L^2$ inner product
$\langle z^\times, w^\times \rangle = \sum_{j \in \alpha} \langle z_j, w_j \rangle$. -/
abbrev CartesianSpace (α : Type*) (V : Type*) : Type _ :=
  PiLp 2 (fun _ : α ↦ V)

section BasisAndPerm

variable {ι α : Type*} [Fintype ι] [Fintype α]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Standard basis vector $f_{ij} = (\delta_{kj} f_i)_{k \in \alpha} \in \times^\alpha V$
associated with an orthonormal basis `f` of `V`. -/
def stdBasisVec [DecidableEq α] (f : OrthonormalBasis ι ℂ V) (i : ι) (j : α) :
    CartesianSpace α V :=
  WithLp.toLp 2 (Pi.single j (f i))

omit [Fintype α] in
@[simp]
theorem stdBasisVec_apply [DecidableEq α] (f : OrthonormalBasis ι ℂ V) (i : ι) (j k : α) :
    stdBasisVec f i j k = if k = j then f i else 0 := by
  simp [stdBasisVec]

/-- Inner product between two standard basis vectors $f_{ij}$ and $f_{rs}$. -/
theorem inner_stdBasisVec [DecidableEq ι] [DecidableEq α] (f : OrthonormalBasis ι ℂ V)
    (i r : ι) (j s : α) :
    ⟪stdBasisVec f i j, stdBasisVec f r s⟫_ℂ =
      if i = r ∧ j = s then 1 else 0 := by
  classical
  rw [PiLp.inner_apply]
  have hterm : ∀ k : α,
      ⟪stdBasisVec f i j k, stdBasisVec f r s k⟫_ℂ =
        if k = j ∧ j = s ∧ i = r then 1 else 0 := by
    intro k
    rw [stdBasisVec_apply, stdBasisVec_apply]
    by_cases hkj : k = j
    · subst hkj
      by_cases hks : k = s
      · subst hks
        simp only [↓reduceIte, true_and]
        by_cases hir : i = r
        · subst hir
          simp [f.orthonormal.1]
        · simp [hir, f.orthonormal.2 hir]
      · simp [hks]
    · simp [hkj]
  simp_rw [hterm]
  by_cases hj : j = s
  · subst hj
    by_cases hir : i = r
    · subst hir
      simp
    · simp [hir]
  · simp [hj]

/-- The family $\{f_{ij}\}_{(i, j) \in \iota \times \alpha}$ is orthonormal in $\times^\alpha V$. -/
theorem orthonormal_stdBasisVec [DecidableEq α] (f : OrthonormalBasis ι ℂ V) :
    Orthonormal ℂ (fun p : ι × α ↦ stdBasisVec f p.1 p.2) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  rw [inner_stdBasisVec]
  simp [Prod.ext_iff]

/-- The induced orthonormal basis $\mathbb{E}^\times = \{f_{ij}\}$ of $\times^\alpha V$. -/
def stdBasisVecOrthonormalBasis (f : OrthonormalBasis ι ℂ V) :
    OrthonormalBasis (ι × α) ℂ (CartesianSpace α V) :=
  (Pi.orthonormalBasis (fun _ : α ↦ f)).reindex
    ((Equiv.sigmaEquivProd α ι).trans (Equiv.prodComm α ι))

@[simp]
theorem stdBasisVecOrthonormalBasis_apply [DecidableEq α] (f : OrthonormalBasis ι ℂ V)
    (p : ι × α) :
    stdBasisVecOrthonormalBasis f p = stdBasisVec f p.1 p.2 := by
  ext k
  simp only [stdBasisVecOrthonormalBasis, OrthonormalBasis.reindex_apply, Equiv.symm_trans_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Equiv.sigmaEquivProd_symm_apply,
    Pi.orthonormalBasis_apply, PiLp.ofLp_single, stdBasisVec_apply]
  by_cases hk : k = p.2
  · subst hk
    simp
  · simp [hk]

/-- The Cartesian permutation unitary operator $Q(\tau) : \times^\alpha V \simeq_{\mathrm{li}}
\times^\alpha V$ defined by $Q(\tau)(u)_k = u_{\tau^{-1}(k)}$. -/
def cartesianPermOp (τ : Equiv.Perm α) : CartesianSpace α V ≃ₗᵢ[ℂ] CartesianSpace α V where
  toFun u := WithLp.toLp 2 (fun k ↦ u (τ⁻¹ k))
  map_add' u v := by ext k; rfl
  map_smul' c u := by ext k; rfl
  invFun u := WithLp.toLp 2 (fun k ↦ u (τ k))
  left_inv u := by ext k; simp
  right_inv u := by ext k; simp
  norm_map' u := by
    simp only [PiLp.norm_eq_of_L2]
    congr 1
    exact Equiv.sum_comp τ⁻¹ (fun k ↦ ‖u k‖ ^ 2)

@[simp]
theorem cartesianPermOp_apply (τ : Equiv.Perm α) (u : CartesianSpace α V) (k : α) :
    cartesianPermOp τ u k = u (τ⁻¹ k) :=
  rfl

@[simp]
theorem cartesianPermOp_one (u : CartesianSpace α V) :
    cartesianPermOp (1 : Equiv.Perm α) u = u := by
  ext k
  rfl

@[simp]
theorem cartesianPermOp_mul (σ τ : Equiv.Perm α) (u : CartesianSpace α V) :
    cartesianPermOp (σ * τ) u = cartesianPermOp σ (cartesianPermOp τ u) := by
  ext k
  rfl

@[simp]
theorem cartesianPermOp_inv (τ : Equiv.Perm α) (u : CartesianSpace α V) :
    cartesianPermOp τ⁻¹ u = (cartesianPermOp τ).symm u := by
  ext k
  rfl

/-- $Q(\tau)(f_{ij}) = f_{i, \tau(j)}$. -/
@[simp]
theorem cartesianPermOp_stdBasisVec [DecidableEq α] (τ : Equiv.Perm α)
    (f : OrthonormalBasis ι ℂ V) (i : ι) (j : α) :
    cartesianPermOp τ (stdBasisVec f i j) = stdBasisVec f i (τ j) := by
  ext k
  simp [cartesianPermOp_apply, stdBasisVec_apply, Equiv.symm_apply_eq]

/-- Adjoint identity $\langle Q(\tau) u, v \rangle = \langle u, Q(\tau^{-1}) v \rangle$. -/
theorem inner_cartesianPermOp_left (τ : Equiv.Perm α) (u v : CartesianSpace α V) :
    ⟪cartesianPermOp τ u, v⟫_ℂ = ⟪u, cartesianPermOp τ⁻¹ v⟫_ℂ := by
  calc ⟪cartesianPermOp τ u, v⟫_ℂ
      = ⟪cartesianPermOp τ u, cartesianPermOp τ (cartesianPermOp τ⁻¹ v)⟫_ℂ := by
          rw [← cartesianPermOp_mul, mul_inv_cancel, cartesianPermOp_one]
    _ = ⟪u, cartesianPermOp τ⁻¹ v⟫_ℂ :=
          (cartesianPermOp τ).inner_map_map u (cartesianPermOp τ⁻¹ v)

end BasisAndPerm

/-! ### Complex Irreducible Characters and Character Inner Product -/

section Characters

/-- `IsIrreducibleCharacter G χ` holds when `χ : G → ℂ` is the character of a finite-dimensional
irreducible complex representation of `G`. -/
def IsIrreducibleCharacter (G : Type*) [Group G] (χ : G → ℂ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
    (ρ : Representation ℂ G W), Representation.IsIrreducible ρ ∧ χ = ρ.character

variable {G : Type*} [Group G]

/-- Any multiplicative homomorphism `χ : G →* ℂ` is an irreducible character of degree $1$. -/
theorem IsIrreducibleCharacter.of_monoidHom (χ : G →* ℂ) :
    IsIrreducibleCharacter G χ := by
  let ρ : Representation ℂ G ℂ :=
    { toFun := fun g ↦ (χ g) • (1 : Module.End ℂ ℂ)
      map_one' := by simp
      map_mul' := fun g h ↦ by ext; simp [mul_comm] }
  have hnt : Nontrivial (Subrepresentation ρ) :=
    ⟨⟨⊥, ⊤, fun h ↦ by
      have h1 : (1 : ℂ) ∈ (⊥ : Subrepresentation ρ) :=
        h.symm ▸ (trivial : (1 : ℂ) ∈ (⊤ : Subrepresentation ρ))
      exact one_ne_zero h1⟩⟩
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, ρ, ⟨fun S ↦ ?_⟩, ?_⟩
  · by_cases h0 : S.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.toSubmodule_injective h0)
    · right
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = ⊤
      rw [eq_top_iff]
      intro z _
      obtain ⟨w, hwS, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      have h1 : (1 : ℂ) ∈ S.toSubmodule := by
        simpa [hw0] using S.toSubmodule.smul_mem w⁻¹ hwS
      simpa using S.toSubmodule.smul_mem z h1
  · ext g
    simp [ρ, Representation.character]

/-- The degree $\chi(1)$ of an irreducible character is a positive natural number. -/
theorem IsIrreducibleCharacter.exists_nat_degree {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) :
    ∃ d : ℕ, 0 < d ∧ χ 1 = d := by
  obtain ⟨W, _, _, _, ρ, _, rfl⟩ := hχ
  have hnt : Nontrivial W := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : Subsingleton (Subrepresentation ρ) :=
      ⟨fun A B ↦ Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)⟩
    exact bot_ne_top (Subsingleton.elim (⊥ : Subrepresentation ρ) ⊤)
  refine ⟨Module.finrank ℂ W, Module.finrank_pos, ?_⟩
  simp

theorem IsIrreducibleCharacter.one_ne_zero {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) :
    χ 1 ≠ 0 := by
  obtain ⟨d, hd, h1⟩ := hχ.exists_nat_degree
  rw [h1]
  exact Nat.cast_ne_zero.mpr hd.ne'

/-- For a finite group, $\chi(g^{-1}) = \overline{\chi(g)}$ for every irreducible character
$\chi$. -/
theorem IsIrreducibleCharacter.apply_inv [Finite G] {χ : G → ℂ}
    (hχ : IsIrreducibleCharacter G χ) (g : G) :
    χ g⁻¹ = star (χ g) := by
  cases nonempty_fintype G
  obtain ⟨W, _, _, _, ρ, _, rfl⟩ := hχ
  let b := Module.finBasis ℂ W
  let coord : W → Fin (Module.finrank ℂ W) → ℂ := fun w m ↦ b.equivFun w m
  let inner0 : W → W → ℂ := fun u v ↦
    ∑ x : G, ∑ k, star (coord (ρ x u) k) * coord (ρ x v) k
  have hunitary : ∀ (h : G) (u v : W), inner0 (ρ h u) (ρ h v) = inner0 u v := by
    intro h u v
    dsimp [inner0]
    have hmul : ∀ (x : G) (w : W), ρ x (ρ h w) = ρ (x * h) w := by
      intro x w
      rw [map_mul, mul_apply_eq_comp]
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ ↦ rfl)
  let M : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    Matrix.of fun i j ↦ inner0 (b i) (b j)
  have hM_unit : ∀ h : G,
      (LinearMap.toMatrix b b (ρ h))ᴴ * M * (LinearMap.toMatrix b b (ρ h)) = M := by
    intro h
    let B := LinearMap.toMatrix b b (ρ h)
    have hB : ∀ (k m : Fin (Module.finrank ℂ W)) (x : G),
        coord (ρ x (ρ h (b k))) m = ∑ l, B l k * coord (ρ x (b l)) m := by
      intro k m x
      have h1 : ρ h (b k) = ∑ l, B l k • b l := by
        rw [← b.sum_repr (ρ h (b k))]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [B, LinearMap.toMatrix_apply]
      rw [h1, map_sum]
      simp_rw [map_smul]
      simp [coord]
    ext i j
    have hunit : inner0 (ρ h (b i)) (ρ h (b j)) = inner0 (b i) (b j) := hunitary h (b i) (b j)
    calc ((LinearMap.toMatrix b b (ρ h))ᴴ * M * (LinearMap.toMatrix b b (ρ h))) i j
        = ∑ l, (∑ k, star (B k i) * inner0 (b k) (b l)) * B l j := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, M, B]
      _ = ∑ l, ∑ k, ∑ x : G, ∑ m,
            star (B k i) * (star (coord (ρ x (b k)) m) * coord (ρ x (b l)) m) * B l j := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [inner0, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ x : G, ∑ m, (∑ k, star (B k i) * star (coord (ρ x (b k)) m)) *
            (∑ l, B l j * coord (ρ x (b l)) m) := by
          calc ∑ l, ∑ k, ∑ x : G, ∑ m,
                star (B k i) * (star (coord (ρ x (b k)) m) * coord (ρ x (b l)) m) * B l j
              = ∑ l, ∑ x : G, ∑ m, ∑ k,
                  star (B k i) * (star (coord (ρ x (b k)) m) * coord (ρ x (b l)) m) * B l j := by
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
            _ = ∑ x : G, ∑ m, ∑ k, ∑ l,
                  star (B k i) * (star (coord (ρ x (b k)) m) * coord (ρ x (b l)) m) * B l j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
            _ = ∑ x : G, ∑ m, (∑ k, star (B k i) * star (coord (ρ x (b k)) m)) *
                  (∑ l, B l j * coord (ρ x (b l)) m) := by
                refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                ring
      _ = ∑ x : G, ∑ m, star (∑ k, B k i * coord (ρ x (b k)) m) *
            ∑ l, B l j * coord (ρ x (b l)) m := by
          simp_rw [star_sum, star_mul']
      _ = inner0 (ρ h (b i)) (ρ h (b j)) := by
          simp only [inner0, hB]
      _ = M i j := by
          rw [hunit]
          simp [M]
  have hM_det : M.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hquad : (∑ i, star (v i) * (M.mulVec v) i) = 0 := by simp [hMv]
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, inner0, Finset.mul_sum] at hquad
    have hpos : ∀ (x : G) (m : Fin (Module.finrank ℂ W)),
        Complex.normSq (∑ j, v j * coord (ρ x (b j)) m) = 0 := by
      have hswap : (∑ x : G, ∑ m, Complex.normSq (∑ j, v j * coord (ρ x (b j)) m)) = 0 := by
        have h2 : ∀ (x : G) (m : Fin (Module.finrank ℂ W)),
            (Complex.normSq (∑ j, v j * coord (ρ x (b j)) m) : ℂ) =
              ∑ i, ∑ j, star (v i) * ((star (coord (ρ x (b i)) m) *
                coord (ρ x (b j)) m) * v j) := by
          intro x m
          rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [star_mul']
          ring
        have h3 : ((∑ x : G, ∑ m, Complex.normSq (∑ j, v j * coord (ρ x (b j)) m) : ℝ) : ℂ) =
            0 := by
          push_cast
          simp_rw [h2]
          have h4 : (∑ x : G, ∑ m, ∑ i, ∑ j,
              star (v i) * ((star (coord (ρ x (b i)) m) * coord (ρ x (b j)) m) * v j)) =
              ∑ i, ∑ j, star (v i) *
                ((∑ x : G, ∑ m, star (coord (ρ x (b i)) m) * coord (ρ x (b j)) m) * v j) := by
            calc ∑ x : G, ∑ m, ∑ i, ∑ j,
                  star (v i) * ((star (coord (ρ x (b i)) m) * coord (ρ x (b j)) m) * v j)
                = ∑ x : G, ∑ i, ∑ j, ∑ m,
                  star (v i) * ((star (coord (ρ x (b i)) m) * coord (ρ x (b j)) m) * v j) := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
              _ = ∑ i, ∑ j, ∑ x : G, ∑ m,
                  star (v i) * ((star (coord (ρ x (b i)) m) * coord (ρ x (b j)) m) * v j) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
              _ = ∑ i, ∑ j, star (v i) *
                  ((∑ x : G, ∑ m, star (coord (ρ x (b i)) m) * coord (ρ x (b j)) m) * v j) := by
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [h4, hquad]
        exact_mod_cast h3
      have hnonneg : ∀ x ∈ (Finset.univ : Finset G),
          0 ≤ ∑ m, Complex.normSq (∑ j, v j * coord (ρ x (b j)) m) :=
        fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
      intro x m
      have hx := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hswap x (Finset.mem_univ x)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Complex.normSq_nonneg _).mp hx m
        (Finset.mem_univ m)
    have hv_zero : v = 0 := by
      ext j
      have hm := Complex.normSq_eq_zero.mp (hpos 1 j)
      have hone : ∀ x, coord (ρ 1 (b x)) j = if x = j then 1 else 0 := by
        intro x
        simp [coord, Finsupp.single_apply, eq_comm]
      simp_rw [hone] at hm
      simpa using hm
    exact hv0 hv_zero
  have hM_inv : IsUnit M.det := Ne.isUnit hM_det
  let A := LinearMap.toMatrix b b (ρ g)
  let Ainv := LinearMap.toMatrix b b (ρ g⁻¹)
  have hAAinv : A * Ainv = 1 := by
    rw [← LinearMap.toMatrix_mul, ← map_mul, mul_inv_cancel, map_one, LinearMap.toMatrix_one]
  have hMAinv : M * Ainv = Aᴴ * M := by
    calc M * Ainv = (Aᴴ * M * A) * Ainv := by rw [hM_unit g]
      _ = Aᴴ * M * (A * Ainv) := by simp [Matrix.mul_assoc]
      _ = Aᴴ * M := by rw [hAAinv, Matrix.mul_one]
  have hAinv_eq : Ainv = M⁻¹ * (Aᴴ * M) := by
    calc Ainv = (M⁻¹ * M) * Ainv := by rw [Matrix.nonsing_inv_mul _ hM_inv, Matrix.one_mul]
      _ = M⁻¹ * (M * Ainv) := by rw [Matrix.mul_assoc]
      _ = M⁻¹ * (Aᴴ * M) := by rw [hMAinv]
  rw [Representation.character, Representation.character,
    LinearMap.trace_eq_matrix_trace (b := b) (f := ρ g⁻¹),
    LinearMap.trace_eq_matrix_trace (b := b) (f := ρ g)]
  change Ainv.trace = star A.trace
  rw [hAinv_eq, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM_inv,
    Matrix.mul_one, Matrix.trace_conjTranspose]

/-- Conjugacy invariance $\chi(h g h^{-1}) = \chi(g)$ of irreducible characters. -/
theorem IsIrreducibleCharacter.conj {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (g h : G) :
    χ (h * g * h⁻¹) = χ g := by
  obtain ⟨W, _, _, _, ρ, _, rfl⟩ := hχ
  exact Representation.char_conj ρ g h

/-- Schur convolution identity for a complex irreducible character $\chi$:
$\sum_{\sigma \in G} \chi(\sigma) \chi(\sigma^{-1} \tau) = \frac{|G|}{\chi(1)} \chi(\tau)$. -/
theorem IsIrreducibleCharacter.schur_sum [Fintype G] {χ : G → ℂ}
    (hχ : IsIrreducibleCharacter G χ) (τ : G) :
    ∑ σ : G, χ σ * χ (σ⁻¹ * τ) = (Fintype.card G : ℂ) / χ 1 * χ τ := by
  obtain ⟨W, _, _, _, ρ, _, rfl⟩ := hχ
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv : Invertible (Nat.card G : ℂ) := by
    rw [Nat.card_eq_fintype_card]
    exact invertibleOfNonzero hcard_ne
  let T : W →ₗ[ℂ] W := ∑ σ : G, ρ.character σ • ρ σ⁻¹
  have hT_comm : ∀ h : G, T ∘ₗ ρ h = ρ h ∘ₗ T := by
    intro h
    dsimp [T]
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Fintype.sum_equiv (Equiv.mk (fun σ ↦ h⁻¹ * σ * h) (fun σ ↦ h * σ * h⁻¹)
      (fun σ ↦ by group) (fun σ ↦ by group)) _ _ fun σ ↦ ?_
    have hconj : ρ.character (h⁻¹ * σ * h) = ρ.character σ := by
      simpa [inv_inv] using Representation.char_conj ρ σ h⁻¹
    have hmul : σ⁻¹ * h = h * (h⁻¹ * σ * h)⁻¹ := by group
    simp only [Equiv.coe_fn_mk, hconj]
    congr 1
    have hact : (ρ (σ⁻¹ * h)) x = (ρ (h * (h⁻¹ * σ * h)⁻¹)) x :=
      congrArg (fun k ↦ (ρ k) x) hmul
    rw [map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp] at hact
    exact hact
  let fT : Representation.IntertwiningMap ρ ρ := ⟨T, hT_comm⟩
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective fT
  have hT_eq : T = c • LinearMap.id := by
    have := congrArg Representation.IntertwiningMap.toLinearMap hc
    ext x
    simpa [fT, Algebra.algebraMap_eq_smul_one] using (LinearMap.congr_fun this x).symm
  have htrT : LinearMap.trace ℂ W T = (Fintype.card G : ℂ) := by
    dsimp [T]
    rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
    have horth := Representation.char_orthonormal ρ ρ
    simp only [Nat.card_eq_fintype_card, Nonempty.intro (Representation.Equiv.refl ρ),
      ↓reduceIte] at horth
    rw [inv_mul_eq_iff_eq_mul₀ hcard_ne] at horth
    simpa [Representation.character] using horth
  have htr_c : LinearMap.trace ℂ W T = c * ρ.character 1 := by
    rw [hT_eq, map_smul, smul_eq_mul, Representation.char_one, LinearMap.trace_id, mul_comm]
  have h1_ne : ρ.character 1 ≠ 0 := by
    have hnt : Nontrivial W := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have : Subsingleton (Subrepresentation ρ) :=
        ⟨fun A B ↦ Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)⟩
      exact bot_ne_top (Subsingleton.elim (⊥ : Subrepresentation ρ) ⊤)
    rw [Representation.char_one]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hc_eq : c = (Fintype.card G : ℂ) / ρ.character 1 := by
    rw [eq_div_iff h1_ne, ← htr_c, htrT]
  have hcomp : LinearMap.trace ℂ W (T ∘ₗ ρ τ) =
      ∑ σ : G, ρ.character σ * ρ.character (σ⁻¹ * τ) := by
    have hsum_comp : T ∘ₗ ρ τ = ∑ σ : G, ρ.character σ • (ρ σ⁻¹ ∘ₗ ρ τ) := by
      ext x
      simp [T, LinearMap.sum_apply]
    rw [hsum_comp, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    rw [← Module.End.mul_eq_comp, ← map_mul]
    rfl
  rw [← hcomp, hT_eq, hc_eq, LinearMap.smul_comp, LinearMap.id_comp, map_smul, smul_eq_mul]
  rfl

/-- Orthogonality norm $\sum_{\sigma \in G} \chi(\sigma) \overline{\chi(\sigma)} = |G|$ for an
irreducible character $\chi$. -/
theorem IsIrreducibleCharacter.sum_mul_star [Fintype G] {χ : G → ℂ}
    (hχ : IsIrreducibleCharacter G χ) :
    ∑ σ : G, χ σ * star (χ σ) = (Fintype.card G : ℂ) := by
  have h := hχ.schur_sum 1
  simp only [mul_one, div_mul_cancel₀ _ hχ.one_ne_zero] at h
  simpa [hχ.apply_inv] using h

/-- Inner product of class functions $[\chi, \psi]_G = \frac{1}{|G|} \sum_{g \in G} \chi(g)
\overline{\psi(g)}$. -/
def charInner (G : Type*) [Fintype G] (χ ψ : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, χ g * star (ψ g)

omit [Group G] in
theorem charInner_def [Fintype G] (χ ψ : G → ℂ) :
    charInner G χ ψ = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, χ g * star (ψ g) :=
  rfl

omit [Group G] in
/-- Inner product of $\chi$ with the principal character $1_G$ is
$[\chi, 1_G] = \frac{1}{|G|} \sum_{g \in G} \chi(g)$. -/
theorem charInner_one [Fintype G] (χ : G → ℂ) :
    charInner G χ 1 = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, χ g := by
  simp [charInner]

/-- For an irreducible character $\chi$, $[\chi, 1_G]$ equals the multiplicity of the trivial
representation (hence a non-negative integer with zero imaginary part). -/
theorem IsIrreducibleCharacter.exists_nat_charInner_one [Fintype G] {χ : G → ℂ}
    (hχ : IsIrreducibleCharacter G χ) :
    ∃ m : ℕ, charInner G χ 1 = m := by
  obtain ⟨W, _, _, _, ρ, _, rfl⟩ := hχ
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv : Invertible (Nat.card G : ℂ) := by
    rw [Nat.card_eq_fintype_card]
    exact invertibleOfNonzero hcard_ne
  refine ⟨Module.finrank ℂ (Representation.invariants ρ), ?_⟩
  rw [charInner_one, ← Nat.card_eq_fintype_card, Representation.card_inv_mul_sum_char_eq_finrank]

theorem IsIrreducibleCharacter.charInner_one_im [Fintype G] {χ : G → ℂ}
    (hχ : IsIrreducibleCharacter G χ) :
    (charInner G χ 1).im = 0 := by
  obtain ⟨m, hm⟩ := hχ.exists_nat_charInner_one
  simp [hm]

theorem IsIrreducibleCharacter.charInner_one_re_nonneg [Fintype G] {χ : G → ℂ}
    (hχ : IsIrreducibleCharacter G χ) :
    0 ≤ (charInner G χ 1).re := by
  obtain ⟨m, hm⟩ := hχ.exists_nat_charInner_one
  simp [hm]

/-- Restriction of an irreducible character to a subgroup remains a character, so $[\chi|_H, 1_H]$
is a non-negative integer. -/
theorem IsIrreducibleCharacter.exists_nat_charInner_subgroup_one {χ : G → ℂ}
    (hχ : IsIrreducibleCharacter G χ) (H : Subgroup G) [Fintype H] :
    ∃ m : ℕ, charInner H (fun h : H ↦ χ h.1) 1 = m := by
  obtain ⟨W, _, _, _, ρ, _, rfl⟩ := hχ
  have hcard_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv : Invertible (Nat.card H : ℂ) := by
    rw [Nat.card_eq_fintype_card]
    exact invertibleOfNonzero hcard_ne
  let ρH : Representation ℂ H W := ρ.comp H.subtype
  refine ⟨Module.finrank ℂ (Representation.invariants ρH), ?_⟩
  have hchar : (fun h : H ↦ ρ.character h.1) = ρH.character := rfl
  rw [charInner_one, hchar, ← Nat.card_eq_fintype_card,
    Representation.card_inv_mul_sum_char_eq_finrank]

end Characters

/-! ### Cartesian Symmetrizer and Cartesian Symmetry Classes -/

section Symmetrizer

variable {ι α : Type*} [Fintype ι] [Fintype α]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The Cartesian symmetrizer
$C_\chi = \frac{\chi(1)}{|G|} \sum_{\tau \in G} \chi(\tau) Q(\tau)$
on $\times^\alpha V$. -/
def cartesianSymmetrizer (G : Subgroup (Equiv.Perm α)) [Fintype G] (χ : G → ℂ) :
    CartesianSpace α V →ₗ[ℂ] CartesianSpace α V :=
  (χ 1 / (Fintype.card G : ℂ)) •
    ∑ τ : G, χ τ • (cartesianPermOp (V := V) τ.1).toLinearMap

theorem cartesianSymmetrizer_apply (G : Subgroup (Equiv.Perm α)) [Fintype G] (χ : G → ℂ)
    (u : CartesianSpace α V) :
    cartesianSymmetrizer G χ u =
      (χ 1 / (Fintype.card G : ℂ)) • ∑ τ : G, χ τ • cartesianPermOp τ.1 u := by
  simp [cartesianSymmetrizer, LinearMap.sum_apply]

/-- $C_\chi$ commutes with $Q(\sigma)$ for every $\sigma \in G$. -/
theorem cartesianPermOp_comp_cartesianSymmetrizer (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (σ : G) (u : CartesianSpace α V) :
    cartesianPermOp σ.1 (cartesianSymmetrizer G χ u) =
      cartesianSymmetrizer G χ (cartesianPermOp σ.1 u) := by
  simp only [cartesianSymmetrizer_apply, map_smul, map_sum]
  congr 1
  simp_rw [← cartesianPermOp_mul]
  refine Fintype.sum_equiv (Equiv.mk (fun τ : G ↦ σ * τ * σ⁻¹) (fun τ : G ↦ σ⁻¹ * τ * σ)
    (fun τ ↦ by group) (fun τ ↦ by group)) _ _ fun τ ↦ ?_
  have hconj : χ (σ * τ * σ⁻¹) = χ τ := hχ.conj τ σ
  have hperm : σ.1 * τ.1 = (σ * τ * σ⁻¹).1 * σ.1 := by
    ext k
    simp [Equiv.Perm.mul_apply]
  simp only [Equiv.coe_fn_mk, hconj, hperm]

/-- $C_\chi$ is idempotent ($C_\chi^2 = C_\chi$) when $\chi$ is an irreducible character. -/
theorem cartesianSymmetrizer_idem (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (u : CartesianSpace α V) :
    cartesianSymmetrizer G χ (cartesianSymmetrizer G χ u) = cartesianSymmetrizer G χ u := by
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hstep : ∀ σ : G,
      cartesianPermOp σ.1 (cartesianSymmetrizer G χ u) =
        (χ 1 / (Fintype.card G : ℂ)) •
          ∑ τ : G, χ τ • cartesianPermOp σ.1 (cartesianPermOp τ.1 u) := by
    intro σ
    rw [cartesianSymmetrizer_apply, map_smul, map_sum]
    simp_rw [map_smul]
  have houter : cartesianSymmetrizer G χ (cartesianSymmetrizer G χ u) =
      (χ 1 / (Fintype.card G : ℂ)) •
        ∑ σ : G, χ σ • cartesianPermOp σ.1 (cartesianSymmetrizer G χ u) :=
    cartesianSymmetrizer_apply G χ _
  rw [houter]
  simp_rw [hstep, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hexp :
      ∑ τ : G, ∑ σ : G,
        ((χ 1 / (Fintype.card G : ℂ)) * (χ σ * (χ 1 / (Fintype.card G : ℂ) * χ τ))) •
          cartesianPermOp σ.1 (cartesianPermOp τ.1 u) =
      ∑ π : G,
        ((χ 1 / (Fintype.card G : ℂ)) ^ 2 * ∑ σ : G, χ σ * χ (σ⁻¹ * π)) •
          cartesianPermOp π.1 u := by
    have h1 : ∀ τ : G,
        ∑ σ : G,
          ((χ 1 / (Fintype.card G : ℂ)) * (χ σ * (χ 1 / (Fintype.card G : ℂ) * χ τ))) •
            cartesianPermOp σ.1 (cartesianPermOp τ.1 u) =
        ∑ π : G,
          ((χ 1 / (Fintype.card G : ℂ)) ^ 2 * (χ (π * τ⁻¹) * χ τ)) • cartesianPermOp π.1 u := by
      intro τ
      refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ ↦ ?_
      simp only [Equiv.coe_mulRight, mul_inv_cancel_right]
      congr 1
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mk (fun τ : G ↦ π * τ⁻¹) (fun σ : G ↦ σ⁻¹ * π)
      (fun τ ↦ by group) (fun σ ↦ by group)) _ _ fun τ ↦ ?_
    have hinv_eq : (π * τ⁻¹)⁻¹ * π = τ := by group
    simp only [Equiv.coe_fn_mk, hinv_eq]
  rw [hexp, cartesianSymmetrizer_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [hχ.schur_sum π, smul_smul]
  congr 1
  field_simp [hχ.one_ne_zero, hcard_ne]

/-- $C_\chi$ is self-adjoint ($C_\chi^* = C_\chi$) when $\chi$ is an irreducible character. -/
theorem inner_cartesianSymmetrizer_left (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (u v : CartesianSpace α V) :
    ⟪cartesianSymmetrizer G χ u, v⟫_ℂ = ⟪u, cartesianSymmetrizer G χ v⟫_ℂ := by
  obtain ⟨d, _, hd⟩ := hχ.exists_nat_degree
  simp only [cartesianSymmetrizer_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  simp_rw [starRingEnd_apply]
  have hstar_coeff : star (χ 1 / (Fintype.card G : ℂ)) = χ 1 / (Fintype.card G : ℂ) := by
    simp [hd]
  rw [hstar_coeff]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun τ ↦ ?_
  simp only [Equiv.inv_apply, Subgroup.coe_inv, inner_cartesianPermOp_left, hχ.apply_inv]

/-- The Cartesian symmetry class $V^\chi(G) = C_\chi(\times^\alpha V)$. -/
def cartesianSymmetryClass (G : Subgroup (Equiv.Perm α)) [Fintype G] (χ : G → ℂ) :
    Submodule ℂ (CartesianSpace α V) :=
  LinearMap.range (cartesianSymmetrizer G χ)

theorem mem_cartesianSymmetryClass_iff (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (u : CartesianSpace α V) :
    u ∈ cartesianSymmetryClass G χ ↔ cartesianSymmetrizer G χ u = u := by
  refine ⟨?_, fun h ↦ ⟨u, h⟩⟩
  rintro ⟨w, rfl⟩
  exact cartesianSymmetrizer_idem G hχ w

/-- Standard $\chi$-symmetrized vector $f_{ij}^\chi = C_\chi(f_{ij})$. -/
def symmBasisVec [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G] (χ : G → ℂ)
    (f : OrthonormalBasis ι ℂ V) (i : ι) (j : α) : CartesianSpace α V :=
  cartesianSymmetrizer G χ (stdBasisVec f i j)

/-- Unfolding lemma for `symmBasisVec`. -/
theorem symmBasisVec_def [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G] (χ : G → ℂ)
    (f : OrthonormalBasis ι ℂ V) (i : ι) (j : α) :
    symmBasisVec G χ f i j = cartesianSymmetrizer G χ (stdBasisVec f i j) :=
  rfl

theorem symmBasisVec_mem [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G] (χ : G → ℂ)
    (f : OrthonormalBasis ι ℂ V) (i : ι) (j : α) :
    symmBasisVec G χ f i j ∈ cartesianSymmetryClass G χ :=
  ⟨stdBasisVec f i j, rfl⟩

/-- Equivariance $Q(\sigma)(f_{ij}^\chi) = f_{i, \sigma(j)}^\chi$ for $\sigma \in G$. -/
@[simp]
theorem cartesianPermOp_symmBasisVec [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (σ : G)
    (f : OrthonormalBasis ι ℂ V) (i : ι) (j : α) :
    cartesianPermOp σ.1 (symmBasisVec G χ f i j) = symmBasisVec G χ f i (σ.1 j) := by
  unfold symmBasisVec
  rw [cartesianPermOp_comp_cartesianSymmetrizer G hχ, cartesianPermOp_stdBasisVec]

/-- Inner product of a symmetrized vector with a standard basis vector:
$\langle f_{ij}^\chi, f_{rs} \rangle = \langle f_{ij}^\chi, f_{rs}^\chi \rangle$. -/
theorem inner_symmBasisVec_stdBasisVec [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (f : OrthonormalBasis ι ℂ V)
    (i r : ι) (j s : α) :
    ⟪symmBasisVec G χ f i j, stdBasisVec f r s⟫_ℂ =
      ⟪symmBasisVec G χ f i j, symmBasisVec G χ f r s⟫_ℂ := by
  unfold symmBasisVec
  rw [← inner_cartesianSymmetrizer_left G hχ, cartesianSymmetrizer_idem G hχ]

/-- **Theorem 1.1** (part 1): if $i \ne r$, then $\langle f_{ij}^\chi, f_{rs}^\chi \rangle = 0$. -/
theorem inner_symmBasisVec_of_ne_left [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (f : OrthonormalBasis ι ℂ V)
    {i r : ι} (hir : i ≠ r) (j s : α) :
    ⟪symmBasisVec G χ f i j, symmBasisVec G χ f r s⟫_ℂ = 0 := by
  classical
  rw [← inner_symmBasisVec_stdBasisVec G hχ]
  simp only [symmBasisVec, cartesianSymmetrizer_apply, inner_smul_left, sum_inner,
    cartesianPermOp_stdBasisVec]
  simp_rw [inner_stdBasisVec]
  simp [hir]

/-- **Theorem 1.1** (part 2): if $j$ and $s$ lie in different $G$-orbits, then
$\langle f_{ij}^\chi, f_{rs}^\chi \rangle = 0$. -/
theorem inner_symmBasisVec_of_not_same_orbit [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    [Fintype G] {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (f : OrthonormalBasis ι ℂ V)
    (i r : ι) {j s : α} (horb : ∀ τ : G, τ.1 j ≠ s) :
    ⟪symmBasisVec G χ f i j, symmBasisVec G χ f r s⟫_ℂ = 0 := by
  classical
  rw [← inner_symmBasisVec_stdBasisVec G hχ]
  simp only [symmBasisVec, cartesianSymmetrizer_apply, inner_smul_left, sum_inner,
    cartesianPermOp_stdBasisVec]
  simp_rw [inner_stdBasisVec]
  simp [horb]

/-- **Theorem 1.1** (part 3): if $s = \tau_0(j)$ for $\tau_0 \in G$, then
$\langle f_{ij}^\chi, f_{is}^\chi \rangle =
\frac{\chi(1)}{|G|} \sum_{g \in G_j} \chi(g \tau_0^{-1})$. -/
theorem inner_symmBasisVec_of_smul [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (f : OrthonormalBasis ι ℂ V)
    (i : ι) (j : α) (τ₀ : G) :
    ⟪symmBasisVec G χ f i j, symmBasisVec G χ f i (τ₀.1 j)⟫_ℂ =
      (χ 1 / (Fintype.card G : ℂ)) *
        ∑ g : MulAction.stabilizer G j, χ (g.1 * τ₀⁻¹) := by
  classical
  rw [← inner_symmBasisVec_stdBasisVec G hχ]
  obtain ⟨d, _, hd⟩ := hχ.exists_nat_degree
  simp only [symmBasisVec, cartesianSymmetrizer_apply, inner_smul_left, sum_inner,
    cartesianPermOp_stdBasisVec]
  simp_rw [inner_stdBasisVec, starRingEnd_apply]
  have hstar_coeff : star (χ 1 / (Fintype.card G : ℂ)) = χ 1 / (Fintype.card G : ℂ) := by
    simp [hd]
  rw [hstar_coeff]
  congr 1
  have hfilter :
      (∑ τ : G, star (χ τ) *
        (if True ∧ τ.1 j = τ₀.1 j then (1 : ℂ) else 0)) =
        ∑ τ ∈ Finset.univ.filter (fun τ : G ↦ τ.1 j = τ₀.1 j), χ τ⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← hχ.apply_inv]
    by_cases h : τ.1 j = τ₀.1 j
    · rw [ite_eq_left (⟨trivial, h⟩ : True ∧ τ.1 j = τ₀.1 j), ite_eq_left h, mul_one]
    · rw [ite_eq_right (fun h' : True ∧ τ.1 j = τ₀.1 j ↦ h h'.2), ite_eq_right h, mul_zero]
  rw [hfilter]
  refine Finset.sum_bij
    (fun (τ : G) (hτ : τ ∈ Finset.univ.filter (fun τ : G ↦ τ.1 j = τ₀.1 j)) ↦
      (⟨τ⁻¹ * τ₀, by
        have hτ' : τ.1 j = τ₀.1 j := (Finset.mem_filter.mp hτ).2
        change (τ⁻¹.1 * τ₀.1) j = j
        rw [Equiv.Perm.mul_apply, ← hτ', Subgroup.coe_inv]
        exact Equiv.symm_apply_apply τ.1 j⟩ :
        MulAction.stabilizer G j))
    ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro τ₁ _ τ₂ _ h
    have h1 : τ₁⁻¹ * τ₀ = τ₂⁻¹ * τ₀ := congrArg Subtype.val h
    exact inv_injective (mul_right_cancel h1)
  · intro g _
    refine ⟨τ₀ * g.1⁻¹, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (τ₀.1 * g.1⁻¹.1) j = τ₀.1 j
      rw [Equiv.Perm.mul_apply]
      congr 1
      exact (inv_mem g.2 : g.1⁻¹ ∈ MulAction.stabilizer G j)
    · ext
      simp
  · intro τ _
    congr 1
    group

/-- **Equation (1)**: squared norm of a standard $\chi$-symmetrized vector,
$\|f_{ij}^\chi\|^2 = \frac{\chi(1) [\chi, 1_{G_j}]}{[G : G_j]}$. -/
theorem norm_sq_symmBasisVec [DecidableEq α] (G : Subgroup (Equiv.Perm α)) [Fintype G]
    {χ : G → ℂ} (hχ : IsIrreducibleCharacter G χ) (f : OrthonormalBasis ι ℂ V)
    (i : ι) (j : α) :
    (‖symmBasisVec G χ f i j‖ ^ 2 : ℂ) =
      (χ 1 * charInner (MulAction.stabilizer G j)
        (fun g : MulAction.stabilizer G j ↦ χ g.1) 1) /
          ((MulAction.stabilizer G j).index : ℂ) := by
  classical
  have hnorm : (‖symmBasisVec G χ f i j‖ ^ 2 : ℂ) =
      ⟪symmBasisVec G χ f i j, symmBasisVec G χ f i j⟫_ℂ :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (symmBasisVec G χ f i j)).symm
  rw [hnorm]
  have h1 := inner_symmBasisVec_of_smul G hχ f i j 1
  simp only [OneMemClass.coe_one, Equiv.Perm.coe_one, id_eq, inv_one, mul_one] at h1
  rw [h1, charInner_one]
  have hlag : (Fintype.card G : ℂ) =
      ((MulAction.stabilizer G j).index : ℂ) *
        (Fintype.card (MulAction.stabilizer G j) : ℂ) := by
    have := Subgroup.index_mul_card (MulAction.stabilizer G j)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    exact_mod_cast this.symm
  have hcard_H : (Fintype.card (MulAction.stabilizer G j) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hidx : ((MulAction.stabilizer G j).index : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  rw [hlag]
  field_simp [hcard_H, hidx]

end Symmetrizer

end

end Papers.arxiv_2304_13990
