module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, Shikha Patel, Habibul Islam,
   "$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes",
   arXiv:2305.10404 (v1), https://arxiv.org/abs/2305.10404. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2305_10404.MixedSkewCyclic

/-!
# Gray Map, Distance Preservation, Duality, and Structural Decomposition

Formalization of Section 4 (Gray Map) of Om Prakash, Shikha Patel, and Habibul Islam,
*"$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes"*
(`arXiv:2305.10404v1`), in Lean with standard axioms:

1. **Gray maps $\phi_M$, $\phi_1$, and $\varphi_M$**:
   * Scalar map `ringGrayMap M : IdempRing R → (Fin 2 → R)` sending
     $r = \xi_1 r_1 + \xi_2 r_2$ ($r_1 = r.\mathrm{fst}$, $r_2 = r.\mathrm{idempSnd}$) to
     $(r_1, r_2) M$, `ringGrayLinearMap M`, `ringGrayLinearEquiv M` (when $\det M \in R^\times$ or
     $M M^T = \gamma I_2$ with $\gamma \in R^\times$), and `ringGrayMap1` for $M = I_2$.
   * Extensions `ringWordGrayMap M : (Fin β → IdempRing R) →ₗ[R] (Fin (2 * β) → R)`,
     `mixedGrayMap M : MixedWord R α β →ₗ[R] (Fin (α + 2 * β) → R)`, `mixedGrayLinearEquiv M`,
     and `mixedGrayCode M C`.
2. **Lee weight, Lee distance, and isometry**: `ringLeeWeight`, `ringWordLeeWeight`,
   `mixedLeeWeight`, `mixedLeeDist`, `mixedMinLeeDist`, exact Hamming preservation, and
   $F$-linearity and bijectivity for $M \in GL_2(F)$ (Proposition 1).
3. **Parameters of the Gray image**: Under $M \in GL_2(F)$, `mixedGrayCode M C` preserves
   $F$-dimension, cardinality, and minimum distance (`HasCodeParameters (mixedGrayCode M C) k d_L`).
4. **Duality and separability equivalence**: For $M M^T = \gamma I_2$,
   $\varphi_M(\mathcal{C}^\perp) \subseteq \varphi_M(\mathcal{C})^\perp$ holds for all
   $\mathcal{C}$; if $\mathcal{C}$ is self-dual then $\mathcal{C}$ is separable and
   $\varphi_M(\mathcal{C})$ is self-dual (for $\gamma \ne 0$); and when $\gamma \ne 0$,
   $\varphi_M(\mathcal{C})^\perp = \varphi_M(\mathcal{C}^\perp)$ holds **if and only if**
   `IsSeparableMixedCode C`.
5. **Component skew cyclicity and decomposition**: For any $\mathbb{F}_q\mathcal{R}$-skew cyclic
   code $\mathcal{C}$, $\mathcal{C}'$, $\mathcal{C}_1$, $\mathcal{C}_2$ are skew cyclic; when
   $\mathcal{C}$ is separable and $M \in GL_2(F)$, $\varphi_M(\mathcal{C}) \simeq_F \mathcal{C}'
   \times \mathcal{C}_1 \times \mathcal{C}_2$ (and for $M = I_2$, permutation equivalent to
   $\mathcal{C}' \otimes \mathcal{C}_1 \otimes \mathcal{C}_2$), with dimension and cardinality
   product laws holding **if and only if** $\mathcal{C}$ is separable.
6. **Non-separable counterexamples and benchmark matrix**: Counterexamples over `ZMod 5` and
   `ZMod 2`, plus $M = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ with $M M^T = 2 I_2$.

## Main declarations

* `Papers.arxiv_2305_10404.ringGrayMap`, `Papers.arxiv_2305_10404.ringGrayLinearMap`,
  `Papers.arxiv_2305_10404.ringGrayLinearEquiv`, `Papers.arxiv_2305_10404.ringGrayMap1`.
* `Papers.arxiv_2305_10404.ringWordGrayMap`, `Papers.arxiv_2305_10404.mixedGrayMap`,
  `Papers.arxiv_2305_10404.mixedGrayLinearEquiv`, `Papers.arxiv_2305_10404.mixedGrayCode`.
* `Papers.arxiv_2305_10404.ringLeeWeight`, `Papers.arxiv_2305_10404.ringWordLeeWeight`,
  `Papers.arxiv_2305_10404.mixedLeeWeight`, `Papers.arxiv_2305_10404.mixedLeeDist`,
  `Papers.arxiv_2305_10404.mixedMinLeeDist`,
  `Papers.arxiv_2305_10404.hasCodeParameters_mixedGrayCode`.
* `Papers.arxiv_2305_10404.dotProduct_mixedGrayMap_of_mul_transpose`,
  `Papers.arxiv_2305_10404.mixedGrayCode_mixedDual_le_euclideanDual`,
  `Papers.arxiv_2305_10404.euclideanDual_mixedGrayCode_eq_iff`,
  `Papers.arxiv_2305_10404.isSelfDual_mixedGrayCode_of_isMixedSelfDual`.
* `Papers.arxiv_2305_10404.isSkewCyclicCode_mixedProjAlpha`,
  `Papers.arxiv_2305_10404.isSkewCyclicCode_ringCodeComp1_mixedProjBeta`,
  `Papers.arxiv_2305_10404.isSkewCyclicCode_ringCodeComp2_mixedProjBeta`,
  `Papers.arxiv_2305_10404.mixedGrayCodeEquivComps`,
  `Papers.arxiv_2305_10404.natCard_mixedGrayCode_eq_mul_iff`.
* `Papers.arxiv_2305_10404.nonSeparableZMod5Code`,
  `Papers.arxiv_2305_10404.nonSelfDualSelfDualGrayZMod2Code`,
  `Papers.arxiv_2305_10404.nonSelfDualSelfDualGrayZMod5Code`.

## Source correspondence & formalization notes

* `Quantum_codes_from_FqR-skew_cyclic_codes.tex`:
  Section 4, lines 256–267 ($\phi$, $\phi_1$ `\eqref{eq2}`, $\varphi$, $w_L$, $d_L$),
  Proposition 1 (`\label{prop1}`, lines 268–290), Theorem 4.1 (lines 291–296), Theorem 4.2
  (lines 298–322), Theorem 4.3 (lines 323–332), and Example matrix (lines 351–359).
* Note: In `arXiv:2305.10404v1`, Section 4, Theorem 4.2 (lines 298–322) and Theorem 4.3
  (lines 323–332) omit `IsSeparableMixedCode C`. Without separability,
  $\varphi(\mathcal{C})^\perp = \varphi(\mathcal{C}^\perp)$,
  `φ(C) self-dual → C self-dual`, and
  $|\varphi(\mathcal{C})| = |\mathcal{C}'||\mathcal{C}_1||\mathcal{C}_2|$ all fail in general
  (witnessed by `nonSeparableZMod5Code` and `nonSelfDualSelfDualGrayZMod2Code`).
-/

@[expose] public section

open Matrix TauCeti

namespace Papers.arxiv_2305_10404

/-! ### 1. Scalar and mixed-alphabet Gray maps ($\phi_M$, $\phi_1$, $\varphi_M$) -/

section GrayMaps

variable {R : Type*} [CommRing R]

/-- Coordinate block equivalence identifying `(j, s) : Fin β × Fin 2` with `2 * j + s` in
`Fin (2 * β)`. -/
def blockTwoEquiv (β : ℕ) : Fin β × Fin 2 ≃ Fin (2 * β) :=
  finProdFinEquiv.trans (finCongr (mul_comm β 2))

theorem blockTwoEquiv_def (β : ℕ) :
    blockTwoEquiv β = finProdFinEquiv.trans (finCongr (mul_comm β 2)) := rfl

@[simp, grind =]
theorem blockTwoEquiv_apply_val (β : ℕ) (j : Fin β) (s : Fin 2) :
    ((blockTwoEquiv β (j, s) : Fin (2 * β)) : ℕ) = 2 * (j : ℕ) + (s : ℕ) := by
  simp [blockTwoEquiv, add_comm]

/-- Scalar Gray map $\phi_M : \mathcal{R} \to R^2$ sending $r = \xi_1 r_1 + \xi_2 r_2$ (with
$r_1 = r.\mathrm{fst}$ and $r_2 = r.\mathrm{idempSnd}$) to $(r_1, r_2) M$. -/
def ringGrayMap (M : Matrix (Fin 2) (Fin 2) R) (r : IdempRing R) : Fin 2 → R :=
  vecMul ![r.fst, r.idempSnd] M

theorem ringGrayMap_def (M : Matrix (Fin 2) (Fin 2) R) (r : IdempRing R) :
    ringGrayMap M r = vecMul ![r.fst, r.idempSnd] M := rfl

@[simp, grind =]
theorem ringGrayMap_apply (M : Matrix (Fin 2) (Fin 2) R) (r : IdempRing R) (s : Fin 2) :
    ringGrayMap M r s = vecMul ![r.fst, r.idempSnd] M s := rfl

@[simp]
theorem ringGrayMap_ofIdemp (M : Matrix (Fin 2) (Fin 2) R) (r₁ r₂ : R) :
    ringGrayMap M (IdempRing.ofIdemp r₁ r₂) = vecMul ![r₁, r₂] M := by simp [ringGrayMap]

theorem vecTwo_fst_idempSnd_add (r s : IdempRing R) :
    ![(r + s).fst, (r + s).idempSnd] = ![r.fst, r.idempSnd] + ![s.fst, s.idempSnd] := by
  ext i; fin_cases i <;> simp

theorem vecTwo_fst_idempSnd_smul (c : R) (r : IdempRing R) :
    ![(c • r).fst, (c • r).idempSnd] = c • ![r.fst, r.idempSnd] := by
  ext i; fin_cases i <;> simp

@[simp]
theorem ringGrayMap_zero (M : Matrix (Fin 2) (Fin 2) R) : ringGrayMap M 0 = 0 := by
  have h0 : ![(0 : IdempRing R).fst, (0 : IdempRing R).idempSnd] = (0 : Fin 2 → R) := by
    ext i; fin_cases i <;> simp
  rw [ringGrayMap, h0, zero_vecMul]

@[simp]
theorem ringGrayMap_add (M : Matrix (Fin 2) (Fin 2) R) (r s : IdempRing R) :
    ringGrayMap M (r + s) = ringGrayMap M r + ringGrayMap M s := by
  rw [ringGrayMap, vecTwo_fst_idempSnd_add, add_vecMul]; rfl

@[simp]
theorem ringGrayMap_smul (M : Matrix (Fin 2) (Fin 2) R) (c : R) (r : IdempRing R) :
    ringGrayMap M (c • r) = c • ringGrayMap M r := by
  rw [ringGrayMap, vecTwo_fst_idempSnd_smul, smul_vecMul]; rfl

@[simp]
theorem ringGrayMap_neg (M : Matrix (Fin 2) (Fin 2) R) (r : IdempRing R) :
    ringGrayMap M (-r) = -ringGrayMap M r := by
  rw [← neg_one_smul R r, ringGrayMap_smul, neg_one_smul]

@[simp]
theorem ringGrayMap_sub (M : Matrix (Fin 2) (Fin 2) R) (r s : IdempRing R) :
    ringGrayMap M (r - s) = ringGrayMap M r - ringGrayMap M s := by
  rw [sub_eq_add_neg, ringGrayMap_add, ringGrayMap_neg, sub_eq_add_neg]

/-- The scalar Gray map $\phi_M : \mathcal{R} \to_R R^2$ bundled as an $R$-linear map. -/
def ringGrayLinearMap (M : Matrix (Fin 2) (Fin 2) R) : IdempRing R →ₗ[R] (Fin 2 → R) where
  toFun := ringGrayMap M; map_add' := ringGrayMap_add M; map_smul' := ringGrayMap_smul M

theorem ringGrayLinearMap_def (M : Matrix (Fin 2) (Fin 2) R) :
    ringGrayLinearMap M =
      { toFun := ringGrayMap M, map_add' := ringGrayMap_add M, map_smul' := ringGrayMap_smul M } :=
  rfl

@[simp, grind =]
theorem ringGrayLinearMap_apply (M : Matrix (Fin 2) (Fin 2) R) (r : IdempRing R) :
    ringGrayLinearMap M r = ringGrayMap M r := rfl

/-- If $M M^T = \gamma I_n$ with $\gamma \in R^\times$, then $\det M$ is a unit in $R$. -/
theorem isUnit_det_of_mul_transpose_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n R} {γ : R} (hγ : IsUnit γ)
    (hM : M * Mᵀ = γ • (1 : Matrix n n R)) : IsUnit M.det := by
  obtain ⟨u, rfl⟩ := hγ
  refine Matrix.isUnit_det_of_right_inverse (B := ((u⁻¹ : Rˣ) : R) • Mᵀ) ?_
  rw [Matrix.mul_smul, hM, smul_smul, Units.inv_mul, one_smul]

/-- When $\det M \in R^\times$, `ringGrayMap M` is an $R$-linear equivalence
$\mathcal{R} \simeq_R R^2$. -/
noncomputable def ringGrayLinearEquiv (M : Matrix (Fin 2) (Fin 2) R) (hM : IsUnit M.det) :
    IdempRing R ≃ₗ[R] (Fin 2 → R) where
  toLinearMap := ringGrayLinearMap M
  invFun v := IdempRing.ofIdemp (vecMul v M⁻¹ 0) (vecMul v M⁻¹ 1)
  left_inv r := by
    have hmul : vecMul (vecMul ![r.fst, r.idempSnd] M) M⁻¹ = ![r.fst, r.idempSnd] := by
      rw [vecMul_vecMul, Matrix.mul_nonsing_inv M hM, vecMul_one]
    change IdempRing.ofIdemp (vecMul (vecMul ![r.fst, r.idempSnd] M) M⁻¹ 0)
        (vecMul (vecMul ![r.fst, r.idempSnd] M) M⁻¹ 1) = r
    rw [hmul]; exact (IdempRing.eq_ofIdemp r).symm
  right_inv v := by
    set w := vecMul v M⁻¹
    have hw : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
    change ringGrayMap M (IdempRing.ofIdemp (w 0) (w 1)) = v
    rw [ringGrayMap_ofIdemp, hw]; dsimp [w]
    rw [vecMul_vecMul, Matrix.nonsing_inv_mul M hM, vecMul_one]

@[simp, grind =]
theorem ringGrayLinearEquiv_apply (M : Matrix (Fin 2) (Fin 2) R) (hM : IsUnit M.det)
    (r : IdempRing R) : ringGrayLinearEquiv M hM r = ringGrayMap M r := rfl

@[simp]
theorem ringGrayLinearEquiv_toLinearMap (M : Matrix (Fin 2) (Fin 2) R) (hM : IsUnit M.det) :
    (ringGrayLinearEquiv M hM).toLinearMap = ringGrayLinearMap M := rfl

/-- When $M M^T = \gamma I_2$ with $\gamma \in R^\times$, `ringGrayMap M` is an $R$-linear
equivalence $\mathcal{R} \simeq_R R^2$. -/
noncomputable def ringGrayLinearEquivOfMulTranspose (M : Matrix (Fin 2) (Fin 2) R) {γ : R}
    (hγ : IsUnit γ) (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) R)) :
    IdempRing R ≃ₗ[R] (Fin 2 → R) :=
  ringGrayLinearEquiv M (isUnit_det_of_mul_transpose_eq_smul hγ hM)

/-- The identity-matrix specialization $\phi_1 : \mathcal{R} \to_R R^2$ sending
$\xi_1 r_1 + \xi_2 r_2 \mapsto (r_1, r_2)$. -/
def ringGrayMap1 : IdempRing R →ₗ[R] (Fin 2 → R) where
  toFun r := ![r.fst, r.idempSnd]
  map_add' := vecTwo_fst_idempSnd_add
  map_smul' := vecTwo_fst_idempSnd_smul

theorem ringGrayMap1_def :
    (ringGrayMap1 : IdempRing R →ₗ[R] (Fin 2 → R)) =
      { toFun := fun r ↦ ![r.fst, r.idempSnd], map_add' := vecTwo_fst_idempSnd_add,
        map_smul' := vecTwo_fst_idempSnd_smul } := rfl

@[simp, grind =]
theorem ringGrayMap1_apply (r : IdempRing R) : ringGrayMap1 r = ![r.fst, r.idempSnd] := rfl

theorem ringGrayMap1_ofIdemp (r₁ r₂ : R) :
    ringGrayMap1 (IdempRing.ofIdemp r₁ r₂) = ![r₁, r₂] := by simp [ringGrayMap1]

/-- For $M = I_2$, the general scalar Gray map `ringGrayMap 1` coincides with `ringGrayMap1`. -/
@[simp]
theorem ringGrayMap_one_eq : ringGrayMap (1 : Matrix (Fin 2) (Fin 2) R) = ringGrayMap1 := by
  funext r; rw [ringGrayMap, vecMul_one, ringGrayMap1_apply]

/-- As $R$-linear maps, `ringGrayLinearMap 1 = ringGrayMap1`. -/
@[simp]
theorem ringGrayLinearMap_one_eq :
    ringGrayLinearMap (1 : Matrix (Fin 2) (Fin 2) R) = ringGrayMap1 := by
  ext r s; rw [ringGrayLinearMap_apply, ringGrayMap_one_eq]

/-- Componentwise extension of `ringGrayMap M` to $\mathcal{R}^\beta \to_R R^{2\beta}$. -/
def ringWordGrayMap {β : ℕ} (M : Matrix (Fin 2) (Fin 2) R) :
    (Fin β → IdempRing R) →ₗ[R] (Fin (2 * β) → R) where
  toFun r k := let p := (blockTwoEquiv β).symm k; ringGrayMap M (r p.1) p.2
  map_add' r₁ r₂ := by
    ext k; exact congrFun (ringGrayMap_add M (r₁ ((blockTwoEquiv β).symm k).1)
      (r₂ ((blockTwoEquiv β).symm k).1)) ((blockTwoEquiv β).symm k).2
  map_smul' c r := by
    ext k; exact congrFun (ringGrayMap_smul M c (r ((blockTwoEquiv β).symm k).1))
      ((blockTwoEquiv β).symm k).2

theorem ringWordGrayMap_def {β : ℕ} (M : Matrix (Fin 2) (Fin 2) R) (r : Fin β → IdempRing R) :
    ringWordGrayMap M r = fun k ↦
      let p := (blockTwoEquiv β).symm k; ringGrayMap M (r p.1) p.2 := rfl

@[simp, grind =]
theorem ringWordGrayMap_apply {β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (r : Fin β → IdempRing R) (k : Fin (2 * β)) :
    ringWordGrayMap M r k =
      ringGrayMap M (r ((blockTwoEquiv β).symm k).1) ((blockTwoEquiv β).symm k).2 := rfl

@[grind =]
theorem ringWordGrayMap_blockTwoEquiv {β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (r : Fin β → IdempRing R) (j : Fin β) (s : Fin 2) :
    ringWordGrayMap M r (blockTwoEquiv β (j, s)) = ringGrayMap M (r j) s := by
  simp [ringWordGrayMap]

/-- When $\det M \in R^\times$, `ringWordGrayMap M` is an $R$-linear equivalence
$\mathcal{R}^\beta \simeq_R R^{2\beta}$. -/
noncomputable def ringWordGrayLinearEquiv {β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (hM : IsUnit M.det) :
    (Fin β → IdempRing R) ≃ₗ[R] (Fin (2 * β) → R) where
  toLinearMap := ringWordGrayMap M
  invFun w j := (ringGrayLinearEquiv M hM).symm (fun s ↦ w (blockTwoEquiv β (j, s)))
  left_inv r := by
    ext j : 1
    have hfun : (fun s ↦ ringWordGrayMap M r (blockTwoEquiv β (j, s))) =
        ringGrayLinearEquiv M hM (r j) := by ext s; exact ringWordGrayMap_blockTwoEquiv M r j s
    change (ringGrayLinearEquiv M hM).symm
      (fun s ↦ ringWordGrayMap M r (blockTwoEquiv β (j, s))) = r j
    rw [hfun, LinearEquiv.symm_apply_apply]
  right_inv w := by
    ext k
    have hk := (blockTwoEquiv β).apply_symm_apply k
    set p := (blockTwoEquiv β).symm k
    change ringGrayMap M
      ((ringGrayLinearEquiv M hM).symm (fun s ↦ w (blockTwoEquiv β (p.1, s)))) p.2 = w k
    have h1 :
        ringGrayMap M
          ((ringGrayLinearEquiv M hM).symm (fun s ↦ w (blockTwoEquiv β (p.1, s)))) =
          fun s ↦ w (blockTwoEquiv β (p.1, s)) :=
      (ringGrayLinearEquiv M hM).apply_symm_apply (fun s ↦ w (blockTwoEquiv β (p.1, s)))
    simpa [p, hk] using congrFun h1 p.2

@[simp, grind =]
theorem ringWordGrayLinearEquiv_apply {β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (hM : IsUnit M.det) (r : Fin β → IdempRing R) :
    ringWordGrayLinearEquiv M hM r = ringWordGrayMap M r := rfl

@[simp]
theorem ringWordGrayLinearEquiv_toLinearMap {β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (hM : IsUnit M.det) :
    (ringWordGrayLinearEquiv (β := β) M hM).toLinearMap = ringWordGrayMap M := rfl

/-- The mixed-alphabet Gray map $\varphi_M : R^\alpha \times \mathcal{R}^\beta \to_R
R^{\alpha + 2\beta}$, keeping the first $\alpha$ coordinates unchanged and applying `ringGrayMap M`
blockwise to the remaining $\beta$ coordinates in $\mathcal{R}$. -/
def mixedGrayMap {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R) :
    MixedWord R α β →ₗ[R] (Fin (α + 2 * β) → R) where
  toFun l k := Sum.elim l.1 (ringWordGrayMap M l.2) (finSumFinEquiv.symm k)
  map_add' l₁ l₂ := by ext k; rcases h : finSumFinEquiv.symm k with i | m <;> simp [h]
  map_smul' c l := by ext k; rcases h : finSumFinEquiv.symm k with i | m <;> simp [h]

theorem mixedGrayMap_def {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R) (l : MixedWord R α β) :
    mixedGrayMap M l = fun k ↦ Sum.elim l.1 (ringWordGrayMap M l.2) (finSumFinEquiv.symm k) :=
  rfl

@[simp, grind =]
theorem mixedGrayMap_apply_castAdd {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (l : MixedWord R α β) (i : Fin α) :
    mixedGrayMap M l (Fin.castAdd (2 * β) i) = l.1 i := by simp [mixedGrayMap]

@[simp, grind =]
theorem mixedGrayMap_apply_natAdd {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (l : MixedWord R α β) (k : Fin (2 * β)) :
    mixedGrayMap M l (Fin.natAdd α k) = ringWordGrayMap M l.2 k := by simp [mixedGrayMap]

@[grind =]
theorem mixedGrayMap_apply_natAdd_block {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (l : MixedWord R α β) (j : Fin β) (s : Fin 2) :
    mixedGrayMap M l (Fin.natAdd α (blockTwoEquiv β (j, s))) = ringGrayMap M (l.2 j) s := by
  simp

theorem mixedGrayMap_comp_finSumFinEquiv {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (l : MixedWord R α β) :
    (mixedGrayMap M l) ∘ finSumFinEquiv = Sum.elim l.1 (ringWordGrayMap M l.2) := by
  ext x; rcases x with i | k <;> simp

/-- When $\det M \in R^\times$, `mixedGrayMap M` is an $R$-linear equivalence
$R^\alpha \times \mathcal{R}^\beta \simeq_R R^{\alpha + 2\beta}$. -/
noncomputable def mixedGrayLinearEquiv {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (hM : IsUnit M.det) :
    MixedWord R α β ≃ₗ[R] (Fin (α + 2 * β) → R) where
  toLinearMap := mixedGrayMap M
  invFun w := (fun i ↦ w (Fin.castAdd (2 * β) i),
      (ringWordGrayLinearEquiv M hM).symm (fun k ↦ w (Fin.natAdd α k)))
  left_inv l := by
    apply Prod.ext
    · ext i; exact mixedGrayMap_apply_castAdd M l i
    · have h2 : (fun k ↦ mixedGrayMap M l (Fin.natAdd α k)) = ringWordGrayMap M l.2 := by
        ext k; exact mixedGrayMap_apply_natAdd M l k
      change (ringWordGrayLinearEquiv M hM).symm
        (fun k ↦ mixedGrayMap M l (Fin.natAdd α k)) = l.2
      rw [h2]; exact (ringWordGrayLinearEquiv M hM).left_inv l.2
  right_inv w := by
    ext k; rw [← finSumFinEquiv.apply_symm_apply k]
    rcases finSumFinEquiv.symm k with i | m
    · simp
    · change mixedGrayMap M (fun i ↦ w (Fin.castAdd (2 * β) i),
          (ringWordGrayLinearEquiv M hM).symm (fun k ↦ w (Fin.natAdd α k))) (Fin.natAdd α m) =
        w (Fin.natAdd α m)
      rw [mixedGrayMap_apply_natAdd]
      exact congrFun ((ringWordGrayLinearEquiv M hM).apply_symm_apply
        (fun k ↦ w (Fin.natAdd α k))) m

@[simp, grind =]
theorem mixedGrayLinearEquiv_apply {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (hM : IsUnit M.det) (l : MixedWord R α β) :
    mixedGrayLinearEquiv M hM l = mixedGrayMap M l := rfl

@[simp]
theorem mixedGrayLinearEquiv_toLinearMap {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (hM : IsUnit M.det) :
    (mixedGrayLinearEquiv (α := α) (β := β) M hM).toLinearMap = mixedGrayMap M := rfl

/-- When $\det M \in R^\times$, `mixedGrayMap M` is bijective. -/
theorem mixedGrayMap_bijective {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R) (hM : IsUnit M.det) :
    Function.Bijective (mixedGrayMap (α := α) (β := β) M) :=
  (mixedGrayLinearEquiv M hM).bijective

/-- When $\det M \in R^\times$, `mixedGrayMap M` is injective. -/
theorem mixedGrayMap_injective {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R) (hM : IsUnit M.det) :
    Function.Injective (mixedGrayMap (α := α) (β := β) M) :=
  (mixedGrayLinearEquiv M hM).injective

/-- The Gray image $\varphi_M(\mathcal{C}) \subseteq R^{\alpha + 2\beta}$ of a mixed-alphabet
$\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$, viewed as a linear code over $R$. -/
def mixedGrayCode {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R) (C : MixedLinearCode R α β) :
    LinearCode R (Fin (α + 2 * β)) :=
  (C.restrictScalars R).map (mixedGrayMap M)

theorem mixedGrayCode_def {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R) (C : MixedLinearCode R α β) :
    mixedGrayCode M C = (C.restrictScalars R).map (mixedGrayMap M) := rfl

@[simp, grind =]
theorem mem_mixedGrayCode_iff {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) R}
    {C : MixedLinearCode R α β} {y : Fin (α + 2 * β) → R} :
    y ∈ mixedGrayCode M C ↔ ∃ l ∈ C, mixedGrayMap M l = y := by simp [mixedGrayCode]

theorem mixedGrayMap_mem_mixedGrayCode_iff {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) R}
    (hM : IsUnit M.det) {C : MixedLinearCode R α β} {l : MixedWord R α β} :
    mixedGrayMap M l ∈ mixedGrayCode M C ↔ l ∈ C := by
  rw [mem_mixedGrayCode_iff]
  exact ⟨fun ⟨l', hl', heq⟩ ↦ (mixedGrayMap_injective M hM heq) ▸ hl', fun hl ↦ ⟨l, hl, rfl⟩⟩

theorem mixedGrayCode_mono {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    {C D : MixedLinearCode R α β} (h : C ≤ D) : mixedGrayCode M C ≤ mixedGrayCode M D :=
  Submodule.map_mono (fun _ hx ↦ h hx)

theorem mixedGrayCode_le_iff {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) R} (hM : IsUnit M.det)
    {C D : MixedLinearCode R α β} : mixedGrayCode M C ≤ mixedGrayCode M D ↔ C ≤ D :=
  ⟨fun h _ hl ↦ (mixedGrayMap_mem_mixedGrayCode_iff hM).mp
    (h (mem_mixedGrayCode_iff.mpr ⟨_, hl, rfl⟩)), mixedGrayCode_mono M⟩

theorem mixedGrayCode_inj {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) R} (hM : IsUnit M.det)
    {C D : MixedLinearCode R α β} : mixedGrayCode M C = mixedGrayCode M D ↔ C = D := by
  simp only [le_antisymm_iff, mixedGrayCode_le_iff hM]

end GrayMaps

/-! ### 2. Lee weight, Lee distance, and distance preservation -/

section LeeWeight

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- The Lee weight $w_L(r) = w_H(\phi_M(r))$ of an element $r \in \mathcal{R}$ with respect to
matrix $M$. -/
def ringLeeWeight (M : Matrix (Fin 2) (Fin 2) R) (r : IdempRing R) : ℕ :=
  hammingNorm (ringGrayMap M r)

theorem ringLeeWeight_def (M : Matrix (Fin 2) (Fin 2) R) (r : IdempRing R) :
    ringLeeWeight M r = hammingNorm (ringGrayMap M r) := rfl

/-- The Lee weight $w_L(r) = \sum_{j=0}^{\beta-1} w_L(r_j)$ of a word $r \in \mathcal{R}^\beta$.
-/
def ringWordLeeWeight {β : ℕ} (M : Matrix (Fin 2) (Fin 2) R) (r : Fin β → IdempRing R) : ℕ :=
  ∑ j : Fin β, ringLeeWeight M (r j)

theorem ringWordLeeWeight_def {β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (r : Fin β → IdempRing R) :
    ringWordLeeWeight M r = ∑ j : Fin β, ringLeeWeight M (r j) := rfl

/-- The Lee weight $w_L(a, r) = w_H(a) + w_L(r)$ of a mixed word $(a, r) \in R^\alpha \times
\mathcal{R}^\beta$. -/
def mixedLeeWeight {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R) (l : MixedWord R α β) : ℕ :=
  hammingNorm l.1 + ringWordLeeWeight M l.2

theorem mixedLeeWeight_def {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R) (l : MixedWord R α β) :
    mixedLeeWeight M l = hammingNorm l.1 + ringWordLeeWeight M l.2 := rfl

/-- The Lee distance $d_L(c, c') = w_L(c - c')$ between two mixed words $c, c' \in R^\alpha \times
\mathcal{R}^\beta$. -/
def mixedLeeDist {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R) (c c' : MixedWord R α β) : ℕ :=
  mixedLeeWeight M (c - c')

theorem mixedLeeDist_def {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (c c' : MixedWord R α β) :
    mixedLeeDist M c c' = mixedLeeWeight M (c - c') := rfl

/-- The minimum Lee distance $d_L(\mathcal{C})$ of an $\mathbb{F}_q\mathcal{R}$-linear code
$\mathcal{C}$ (equal to `0` when $\mathcal{C}$ has at most one word). -/
noncomputable def mixedMinLeeDist {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (C : MixedLinearCode R α β) : ℕ :=
  sInf {d : ℕ | ∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ mixedLeeDist M c c' = d}

theorem mixedMinLeeDist_def {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (C : MixedLinearCode R α β) :
    mixedMinLeeDist M C =
      sInf {d : ℕ | ∃ c ∈ C, ∃ c' ∈ C, c ≠ c' ∧ mixedLeeDist M c c' = d} := rfl

theorem ringWordLeeWeight_eq_hammingNorm_ringWordGrayMap {β : ℕ}
    (M : Matrix (Fin 2) (Fin 2) R) (r : Fin β → IdempRing R) :
    ringWordLeeWeight M r = hammingNorm (ringWordGrayMap M r) := by
  rw [← Equiv.hammingNorm_comp (blockTwoEquiv β)]
  have hcomp : (ringWordGrayMap M r) ∘ (blockTwoEquiv β) =
      fun p : Fin β × Fin 2 ↦ ringGrayMap M (r p.1) p.2 := by
    ext ⟨j, s⟩; simp
  rw [hcomp, hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
  simp only [ringWordLeeWeight, ringLeeWeight, hammingNorm, Finset.card_filter]

/-- The Lee weight of a mixed word equals the Hamming weight of its Gray image. -/
theorem mixedLeeWeight_eq_hammingNorm_mixedGrayMap {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (l : MixedWord R α β) :
    mixedLeeWeight M l = hammingNorm (mixedGrayMap M l) := by
  rw [mixedLeeWeight, ringWordLeeWeight_eq_hammingNorm_ringWordGrayMap,
    ← TauCeti.hammingNorm_sumElim, ← mixedGrayMap_comp_finSumFinEquiv, Equiv.hammingNorm_comp]

/-- The Lee distance between two mixed words equals the Hamming distance between their Gray
images. -/
theorem mixedLeeDist_eq_hammingDist_mixedGrayMap {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (c c' : MixedWord R α β) :
    mixedLeeDist M c c' = hammingDist (mixedGrayMap M c) (mixedGrayMap M c') := by
  rw [mixedLeeDist, mixedLeeWeight_eq_hammingNorm_mixedGrayMap, map_sub,
    TauCeti.hammingDist_eq_hammingNorm_sub]

/-- For an $\mathbb{F}_q\mathcal{R}$-linear code, the minimum Lee distance equals the infimum of
Lee weights of nonzero codewords. -/
theorem mixedMinLeeDist_eq_sInf_mixedLeeWeight {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) R)
    (C : MixedLinearCode R α β) :
    mixedMinLeeDist M C = sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ mixedLeeWeight M c = d} := by
  rw [mixedMinLeeDist_def]; congr 1; ext d; constructor
  · rintro ⟨c, hc, c', hc', hne, rfl⟩
    exact ⟨c - c', C.sub_mem hc hc', sub_ne_zero.mpr hne, rfl⟩
  · rintro ⟨c, hc, hne, rfl⟩
    exact ⟨c, hc, 0, C.zero_mem, hne, by simp [mixedLeeDist]⟩

end LeeWeight

/-! ### 3. Bijectivity over fields and parameters of the Gray image -/

section Parameters

variable {F : Type*} [Field F]

/-- Over a field $F$, any $M \in GL_2(F)$ induces a bijective $F$-linear Gray map
`mixedGrayMap M`. -/
theorem mixedGrayMap_bijective_of_gl {α β : ℕ} (M : Matrix.GeneralLinearGroup (Fin 2) F) :
    Function.Bijective (mixedGrayMap (α := α) (β := β) (M : Matrix (Fin 2) (Fin 2) F)) :=
  mixedGrayMap_bijective (M : Matrix (Fin 2) (Fin 2) F) (Matrix.isUnits_det_units M)

/-- Over a field $F$, if $M M^T = \gamma I_2$ with $\gamma \ne 0$, then `mixedGrayMap M` is an
$F$-linear equivalence. -/
noncomputable def mixedGrayLinearEquivOfMulTranspose {α β : ℕ}
    (M : Matrix (Fin 2) (Fin 2) F) {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F)) :
    MixedWord F α β ≃ₗ[F] (Fin (α + 2 * β) → F) :=
  mixedGrayLinearEquiv M (isUnit_det_of_mul_transpose_eq_smul hγ.isUnit hM)

/-- Over a field $F$, if $M M^T = \gamma I_2$ with $\gamma \ne 0$, then `mixedGrayMap M` is
bijective. -/
theorem mixedGrayMap_bijective_of_mul_transpose {α β : ℕ}
    (M : Matrix (Fin 2) (Fin 2) F) {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F)) :
    Function.Bijective (mixedGrayMap (α := α) (β := β) M) :=
  (mixedGrayLinearEquivOfMulTranspose M hγ hM).bijective

/-- Restricting scalars of a mixed-alphabet code from $\mathcal{R}$ to $R$ induces an $R$-linear
equivalence onto its Gray image when $\det M \in R^\times$. -/
noncomputable def mixedGrayCodeEquiv {R : Type*} [CommRing R] {α β : ℕ}
    (M : Matrix (Fin 2) (Fin 2) R) (hM : IsUnit M.det) (C : MixedLinearCode R α β) :
    C.restrictScalars R ≃ₗ[R] mixedGrayCode M C :=
  (mixedGrayLinearEquiv M hM).submoduleMap (C.restrictScalars R)

/-- When $\det M$ is a unit, the Gray image $\varphi_M(\mathcal{C})$ has the same $F$-dimension
as $\mathcal{C}$. -/
theorem finrank_mixedGrayCode {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) F) (hM : IsUnit M.det)
    (C : MixedLinearCode F α β) :
    Module.finrank F (mixedGrayCode M C) = Module.finrank F C :=
  ((mixedGrayCodeEquiv M hM C).finrank_eq).symm

/-- When $\det M$ is a unit, the Gray image $\varphi_M(\mathcal{C})$ has the same cardinality as
$\mathcal{C}$. -/
theorem natCard_mixedGrayCode {R : Type*} [CommRing R] {α β : ℕ}
    (M : Matrix (Fin 2) (Fin 2) R) (hM : IsUnit M.det) (C : MixedLinearCode R α β) :
    Nat.card (mixedGrayCode M C) = Nat.card C :=
  (Nat.card_congr (mixedGrayCodeEquiv M hM C).toEquiv).symm

/-- When $\det M$ is a unit, the minimum Hamming distance of $\varphi_M(\mathcal{C})$ equals the
minimum Lee distance of $\mathcal{C}$. -/
theorem hammingMinDist_mixedGrayCode {R : Type*} [CommRing R] [DecidableEq R] {α β : ℕ}
    (M : Matrix (Fin 2) (Fin 2) R) (hM : IsUnit M.det) (C : MixedLinearCode R α β) :
    (mixedGrayCode M C : Set (Fin (α + 2 * β) → R)).hammingMinDist = mixedMinLeeDist M C := by
  rw [Set.hammingMinDist_def, mixedMinLeeDist_def]; congr 1; ext d; constructor
  · rintro ⟨y₁, hy₁, y₂, hy₂, hne, rfl⟩
    rw [SetLike.mem_coe, mem_mixedGrayCode_iff] at hy₁ hy₂
    obtain ⟨c₁, hc₁, rfl⟩ := hy₁; obtain ⟨c₂, hc₂, rfl⟩ := hy₂
    exact ⟨c₁, hc₁, c₂, hc₂, fun h ↦ hne (congrArg _ h),
      mixedLeeDist_eq_hammingDist_mixedGrayMap M c₁ c₂⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hne, rfl⟩
    exact ⟨mixedGrayMap M c₁, mem_mixedGrayCode_iff.mpr ⟨c₁, hc₁, rfl⟩,
      mixedGrayMap M c₂, mem_mixedGrayCode_iff.mpr ⟨c₂, hc₂, rfl⟩,
      fun h ↦ hne (mixedGrayMap_injective M hM h),
      (mixedLeeDist_eq_hammingDist_mixedGrayMap M c₁ c₂).symm⟩

/-- If $\mathcal{C}$ is an $\mathbb{F}_q\mathcal{R}$-linear code of length $(\alpha, \beta)$ with
$F$-dimension $k$ and minimum Lee distance $d_L$, and $\det M \ne 0$, then $\varphi_M(\mathcal{C})$
is an $[\alpha + 2\beta, k, d_L]$ linear code over $F$. -/
theorem hasCodeParameters_mixedGrayCode [DecidableEq F] {α β : ℕ}
    (M : Matrix (Fin 2) (Fin 2) F) (hM : IsUnit M.det) (C : MixedLinearCode F α β) :
    HasCodeParameters (mixedGrayCode M C) (Module.finrank F C) (mixedMinLeeDist M C) :=
  ⟨finrank_mixedGrayCode M hM C, hammingMinDist_mixedGrayCode M hM C⟩

/-- Variant of `hasCodeParameters_mixedGrayCode` for $M \in GL_2(F)$. -/
theorem hasCodeParameters_mixedGrayCode_of_gl [DecidableEq F] {α β : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin 2) F) (C : MixedLinearCode F α β) :
    HasCodeParameters (mixedGrayCode (M : Matrix (Fin 2) (Fin 2) F) C) (Module.finrank F C)
      (mixedMinLeeDist (M : Matrix (Fin 2) (Fin 2) F) C) :=
  hasCodeParameters_mixedGrayCode (M : Matrix (Fin 2) (Fin 2) F) (Matrix.isUnits_det_units M) C

/-- Variant of `hasCodeParameters_mixedGrayCode` when $M M^T = \gamma I_2$ with $\gamma \ne 0$. -/
theorem hasCodeParameters_mixedGrayCode_of_mul_transpose [DecidableEq F] {α β : ℕ}
    (M : Matrix (Fin 2) (Fin 2) F) {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F)) (C : MixedLinearCode F α β) :
    HasCodeParameters (mixedGrayCode M C) (Module.finrank F C) (mixedMinLeeDist M C) :=
  hasCodeParameters_mixedGrayCode M (isUnit_det_of_mul_transpose_eq_smul hγ.isUnit hM) C

end Parameters

/-! ### 4. Inner product identity, duality, and separability equivalence -/

section Duality

section CommRing

variable {R : Type*} [CommRing R]

private lemma dotProduct_ringGrayMap_of_mul_transpose {M : Matrix (Fin 2) (Fin 2) R} {γ : R}
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) R)) (r r' : IdempRing R) :
    ringGrayMap M r ⬝ᵥ ringGrayMap M r' = γ * (r.fst * r'.fst + r.idempSnd * r'.idempSnd) := by
  have hvec :
      (![r.fst, r.idempSnd] ᵥ* M) ⬝ᵥ (![r'.fst, r'.idempSnd] ᵥ* M) =
        γ * (![r.fst, r.idempSnd] ⬝ᵥ ![r'.fst, r'.idempSnd]) := by
    rw [← mulVec_transpose M ![r'.fst, r'.idempSnd], dotProduct_mulVec, vecMul_vecMul, hM,
      vecMul_smul, vecMul_one, smul_dotProduct, smul_eq_mul]
  simpa [ringGrayMap, dotProduct, Fin.sum_univ_two] using hvec

private lemma dotProduct_ringWordGrayMap_of_mul_transpose {β : ℕ}
    {M : Matrix (Fin 2) (Fin 2) R} {γ : R}
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) R)) (r r' : Fin β → IdempRing R) :
    ringWordGrayMap M r ⬝ᵥ ringWordGrayMap M r' =
      γ * (((fun j ↦ (r j).fst) ⬝ᵥ (fun j ↦ (r' j).fst)) +
        ((fun j ↦ (r j).idempSnd) ⬝ᵥ (fun j ↦ (r' j).idempSnd))) := by
  rw [← comp_equiv_dotProduct_comp_equiv (ringWordGrayMap M r) (ringWordGrayMap M r')
    (blockTwoEquiv β)]
  simp only [dotProduct, Function.comp_apply]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ j : Fin β,
      ∑ s : Fin 2, ringWordGrayMap M r (blockTwoEquiv β (j, s)) *
          ringWordGrayMap M r' (blockTwoEquiv β (j, s)) =
        γ * ((r j).fst * (r' j).fst + (r j).idempSnd * (r' j).idempSnd) := by
    intro j; simp only [ringWordGrayMap_blockTwoEquiv]
    exact dotProduct_ringGrayMap_of_mul_transpose hM (r j) (r' j)
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]

/-- Key Euclidean inner product identity for $\varphi_M$: when $M M^T = \gamma I_2$,
$\varphi_M(l) \cdot \varphi_M(l') = l_1 \cdot l'_1 + \gamma (r_1 \cdot r'_1 + r_2 \cdot r'_2)$.
-/
theorem dotProduct_mixedGrayMap_of_mul_transpose {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) R}
    {γ : R} (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) R)) (l l' : MixedWord R α β) :
    mixedGrayMap M l ⬝ᵥ mixedGrayMap M l' =
      (l.1 ⬝ᵥ l'.1) + γ *
        (((fun j ↦ (l.2 j).fst) ⬝ᵥ (fun j ↦ (l'.2 j).fst)) +
          ((fun j ↦ (l.2 j).idempSnd) ⬝ᵥ (fun j ↦ (l'.2 j).idempSnd))) := by
  rw [← comp_equiv_dotProduct_comp_equiv (mixedGrayMap M l) (mixedGrayMap M l') finSumFinEquiv,
    mixedGrayMap_comp_finSumFinEquiv, mixedGrayMap_comp_finSumFinEquiv, sumElim_dotProduct_sumElim,
    dotProduct_ringWordGrayMap_of_mul_transpose hM l.2 l'.2]

/-- For every $\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$ (separable or not), if
$M M^T = \gamma I_2$, then $\varphi_M(\mathcal{C}^\perp) \subseteq \varphi_M(\mathcal{C})^\perp$.
-/
theorem mixedGrayCode_mixedDual_le_euclideanDual {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) R}
    {γ : R} (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) R)) (C : MixedLinearCode R α β) :
    mixedGrayCode M (mixedDual C) ≤ (mixedGrayCode M C).euclideanDual := by
  intro y hy
  rw [mem_mixedGrayCode_iff] at hy
  obtain ⟨l', hl', rfl⟩ := hy
  rw [Submodule.mem_euclideanDual]
  intro x hx
  rw [mem_mixedGrayCode_iff] at hx
  obtain ⟨l, hl, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := (mem_mixedDual_iff_dotProduct_eq_zero.mp hl') l hl
  have h2fst : (fun j ↦ (l.2 j).fst) ⬝ᵥ (fun j ↦ (l'.2 j).fst) = 0 := by
    simpa [dotProduct_idempRing_eq] using congrArg IdempRing.fst h2
  have h2snd : (fun j ↦ (l.2 j).idempSnd) ⬝ᵥ (fun j ↦ (l'.2 j).idempSnd) = 0 := by
    simpa [dotProduct_idempRing_eq] using congrArg IdempRing.idempSnd h2
  rw [dotProduct_mixedGrayMap_of_mul_transpose hM l l', h1, h2fst, h2snd, add_zero, mul_zero,
    add_zero]

/-- Any self-dual $\mathbb{F}_q\mathcal{R}$-linear code is automatically separable. -/
theorem isSeparableMixedCode_of_isMixedSelfDual {α β : ℕ} {C : MixedLinearCode R α β}
    (hC : IsMixedSelfDual C) : IsSeparableMixedCode C := by
  change C = mixedDual C at hC; rw [hC]; exact isSeparableMixedCode_mixedDual C

end CommRing

section FieldDimensionHelpers

variable {F : Type*} [Field F]

/-- An $\mathcal{R}$-linear code $\xi_1 C_1 \oplus \xi_2 C_2$ is $F$-linearly equivalent to
$C_1 \times C_2$. -/
def ringCodeFromCompsEquivProd {β : ℕ} (C₁ C₂ : LinearCode F (Fin β)) :
    (ringCodeFromComps C₁ C₂).restrictScalars F ≃ₗ[F] C₁ × C₂ where
  toFun w :=
    (⟨fun j ↦ (w.1 j).fst, (mem_ringCodeFromComps_iff.mp w.2).1⟩,
      ⟨fun j ↦ (w.1 j).idempSnd, (mem_ringCodeFromComps_iff.mp w.2).2⟩)
  invFun p :=
    ⟨wordOfIdemp p.1.1 p.2.1, wordOfIdemp_mem_ringCodeFromComps_iff.mpr ⟨p.1.2, p.2.2⟩⟩
  left_inv w := Subtype.ext (by simpa using (eq_wordOfIdemp w.1).symm)
  right_inv p := by apply Prod.ext <;> apply Subtype.ext <;> ext j <;> simp
  map_add' w₁ w₂ := by apply Prod.ext <;> apply Subtype.ext <;> ext j <;> simp
  map_smul' c w := by apply Prod.ext <;> apply Subtype.ext <;> ext j <;> simp

theorem finrank_ringCodeFromComps {β : ℕ} (C₁ C₂ : LinearCode F (Fin β)) :
    Module.finrank F (ringCodeFromComps C₁ C₂) = Module.finrank F C₁ + Module.finrank F C₂ := by
  change Module.finrank F ((ringCodeFromComps C₁ C₂).restrictScalars F) = _
  rw [(ringCodeFromCompsEquivProd C₁ C₂).finrank_eq, Module.finrank_prod]

theorem finrank_ringCode_eq {β : ℕ} (D : LinearCode (IdempRing F) (Fin β)) :
    Module.finrank F D =
      Module.finrank F (ringCodeComp1 D) + Module.finrank F (ringCodeComp2 D) := by
  conv_lhs => rw [ringCode_eq_ringCodeFromComps D]
  exact finrank_ringCodeFromComps (ringCodeComp1 D) (ringCodeComp2 D)

theorem finrank_ringCode_le {β : ℕ} (D : LinearCode (IdempRing F) (Fin β)) :
    Module.finrank F D ≤ 2 * β := by
  rw [finrank_ringCode_eq]
  have h1 : Module.finrank F (ringCodeComp1 D) ≤ β := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (ringCodeComp1 D)
  have h2 : Module.finrank F (ringCodeComp2 D) ≤ β := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (ringCodeComp2 D)
  omega

theorem finrank_ringCode_euclideanDual {β : ℕ} (D : LinearCode (IdempRing F) (Fin β)) :
    Module.finrank F D.euclideanDual = 2 * β - Module.finrank F D := by
  have h1 := Submodule.finrank_add_finrank_euclideanDual (ringCodeComp1 D)
  have h2 := Submodule.finrank_add_finrank_euclideanDual (ringCodeComp2 D)
  rw [Fintype.card_fin] at h1 h2
  have hD := finrank_ringCode_eq D
  have hdual : Module.finrank F D.euclideanDual =
      Module.finrank F (ringCodeComp1 D).euclideanDual +
        Module.finrank F (ringCodeComp2 D).euclideanDual := by
    conv_lhs => rw [ringCode_eq_ringCodeFromComps D, euclideanDual_ringCodeFromComps]
    exact finrank_ringCodeFromComps _ _
  omega

/-- A direct-product code $\mathcal{C}' \otimes \mathscr{D}$ is $F$-linearly equivalent to
$\mathcal{C}' \times \mathcal{C}_1 \times \mathcal{C}_2$. -/
def mixedCodeProdEquiv {α β : ℕ} (C' : LinearCode F (Fin α))
    (D : LinearCode (IdempRing F) (Fin β)) :
    (mixedCodeProd C' D).restrictScalars F ≃ₗ[F]
      C' × ringCodeComp1 D × ringCodeComp2 D where
  toFun l :=
    (⟨l.1.1, (mem_mixedCodeProd_iff.mp l.2).1⟩,
      ⟨fun j ↦ (l.1.2 j).fst, by
        have hm : l.1.2 ∈ ringCodeFromComps (ringCodeComp1 D) (ringCodeComp2 D) := by
          simpa only [← ringCode_eq_ringCodeFromComps D] using (mem_mixedCodeProd_iff.mp l.2).2
        exact (mem_ringCodeFromComps_iff.mp hm).1⟩,
      ⟨fun j ↦ (l.1.2 j).idempSnd, by
        have hm : l.1.2 ∈ ringCodeFromComps (ringCodeComp1 D) (ringCodeComp2 D) := by
          simpa only [← ringCode_eq_ringCodeFromComps D] using (mem_mixedCodeProd_iff.mp l.2).2
        exact (mem_ringCodeFromComps_iff.mp hm).2⟩)
  invFun p :=
    ⟨(p.1.1, wordOfIdemp p.2.1.1 p.2.2.1), mem_mixedCodeProd_iff.mpr ⟨p.1.2, by
      have hw : wordOfIdemp p.2.1.1 p.2.2.1 ∈
          ringCodeFromComps (ringCodeComp1 D) (ringCodeComp2 D) :=
        wordOfIdemp_mem_ringCodeFromComps_iff.mpr ⟨p.2.1.2, p.2.2.2⟩
      rwa [← ringCode_eq_ringCodeFromComps D] at hw⟩⟩
  left_inv l := Subtype.ext (Prod.ext rfl (by simpa using (eq_wordOfIdemp l.1.2).symm))
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext; rfl
    · apply Prod.ext <;> apply Subtype.ext <;> ext j <;> simp
  map_add' l₁ l₂ := by
    apply Prod.ext
    · apply Subtype.ext; rfl
    · apply Prod.ext <;> apply Subtype.ext <;> ext j <;> simp
  map_smul' c l := by
    apply Prod.ext
    · apply Subtype.ext; rfl
    · apply Prod.ext <;> apply Subtype.ext <;> ext j <;> simp

theorem finrank_mixedCodeProd {α β : ℕ} (C' : LinearCode F (Fin α))
    (D : LinearCode (IdempRing F) (Fin β)) :
    Module.finrank F (mixedCodeProd C' D) =
      Module.finrank F C' + Module.finrank F (ringCodeComp1 D) +
        Module.finrank F (ringCodeComp2 D) := by
  change Module.finrank F ((mixedCodeProd C' D).restrictScalars F) = _
  rw [(mixedCodeProdEquiv C' D).finrank_eq, Module.finrank_prod, Module.finrank_prod, add_assoc]

theorem finrank_mixedCodeProd_eq_add {α β : ℕ} (C' : LinearCode F (Fin α))
    (D : LinearCode (IdempRing F) (Fin β)) :
    Module.finrank F (mixedCodeProd C' D) = Module.finrank F C' + Module.finrank F D := by
  rw [finrank_mixedCodeProd, finrank_ringCode_eq, add_assoc]

theorem finrank_mixedDual {α β : ℕ} (C : MixedLinearCode F α β) :
    Module.finrank F (mixedDual C) =
      α + 2 * β - Module.finrank F (mixedCodeProd (mixedProjAlpha C) (mixedProjBeta C)) := by
  rw [mixedDual_eq_mixedCodeProd, finrank_mixedCodeProd_eq_add, finrank_ringCode_euclideanDual,
    finrank_mixedCodeProd_eq_add]
  have ha := Submodule.finrank_add_finrank_euclideanDual (mixedProjAlpha C)
  rw [Fintype.card_fin] at ha
  have hb := finrank_ringCode_le (mixedProjBeta C)
  omega

private lemma finite_mixedWord (α β : ℕ) : Module.Finite F (MixedWord F α β) :=
  Module.Finite.equiv (mixedGrayLinearEquiv (1 : Matrix (Fin 2) (Fin 2) F) (by simp)).symm

theorem isSeparableMixedCode_iff_finrank_eq {α β : ℕ} (C : MixedLinearCode F α β) :
    IsSeparableMixedCode C ↔
      Module.finrank F C =
        Module.finrank F (mixedCodeProd (mixedProjAlpha C) (mixedProjBeta C)) := by
  have := finite_mixedWord (F := F) α β
  have hle : C.restrictScalars F ≤
      (mixedCodeProd (mixedProjAlpha C) (mixedProjBeta C)).restrictScalars F :=
    fun _ hl ↦ le_mixedCodeProd_proj C hl
  constructor
  · intro hC; rw [← hC]
  · intro hdim
    have heq := Submodule.eq_of_le_of_finrank_eq hle hdim
    rw [isSeparableMixedCode_def]; ext l; exact SetLike.ext_iff.mp heq l

theorem finrank_mixedDual_eq_iff_isSeparable {α β : ℕ} (C : MixedLinearCode F α β) :
    Module.finrank F (mixedDual C) = α + 2 * β - Module.finrank F C ↔
      IsSeparableMixedCode C := by
  have := finite_mixedWord (F := F) α β
  rw [finrank_mixedDual, isSeparableMixedCode_iff_finrank_eq]
  have hle : C.restrictScalars F ≤
      (mixedCodeProd (mixedProjAlpha C) (mixedProjBeta C)).restrictScalars F :=
    fun _ hl ↦ le_mixedCodeProd_proj C hl
  have hfin := Submodule.finrank_mono hle
  change Module.finrank F C ≤
    Module.finrank F (mixedCodeProd (mixedProjAlpha C) (mixedProjBeta C)) at hfin
  have hprod_le :
      Module.finrank F (mixedCodeProd (mixedProjAlpha C) (mixedProjBeta C)) ≤ α + 2 * β := by
    rw [finrank_mixedCodeProd_eq_add]
    have ha : Module.finrank F (mixedProjAlpha C) ≤ α := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (mixedProjAlpha C)
    have hb := finrank_ringCode_le (mixedProjBeta C)
    omega
  omega

end FieldDimensionHelpers

section FieldDuality

variable {F : Type*} [Field F]

/-- Over a field $F$, when $M M^T = \gamma I_2$ with $\gamma \ne 0$, the Gray image of the dual
code coincides with the Euclidean dual of the Gray image **if and only if** $\mathcal{C}$ is
separable. -/
theorem euclideanDual_mixedGrayCode_eq_iff {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) F} {γ : F}
    (hγ : γ ≠ 0) (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F))
    (C : MixedLinearCode F α β) :
    (mixedGrayCode M C).euclideanDual = mixedGrayCode M (mixedDual C) ↔
      IsSeparableMixedCode C := by
  have hdet : IsUnit M.det := isUnit_det_of_mul_transpose_eq_smul hγ.isUnit hM
  have hle := mixedGrayCode_mixedDual_le_euclideanDual hM C
  have hdim_dual :
      Module.finrank F (mixedGrayCode M C).euclideanDual = α + 2 * β - Module.finrank F C := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual (mixedGrayCode M C)
    rw [Fintype.card_fin, finrank_mixedGrayCode M hdet C] at hsum; omega
  constructor
  · intro heq
    rw [← finrank_mixedDual_eq_iff_isSeparable]
    have hfin := congrArg (fun D : LinearCode F (Fin (α + 2 * β)) ↦ Module.finrank F D) heq
    rw [hdim_dual, finrank_mixedGrayCode M hdet (mixedDual C)] at hfin
    exact hfin.symm
  · intro hsep
    apply (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    rw [hdim_dual, finrank_mixedGrayCode M hdet (mixedDual C),
      (finrank_mixedDual_eq_iff_isSeparable C).mpr hsep]

/-- When $\mathcal{C}$ is separable and $M M^T = \gamma I_2$ with $\gamma \ne 0$,
$\varphi_M(\mathcal{C})^\perp = \varphi_M(\mathcal{C}^\perp)$. -/
theorem euclideanDual_mixedGrayCode_of_isSeparable {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) F}
    {γ : F} (hγ : γ ≠ 0) (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F))
    {C : MixedLinearCode F α β} (hsep : IsSeparableMixedCode C) :
    (mixedGrayCode M C).euclideanDual = mixedGrayCode M (mixedDual C) :=
  (euclideanDual_mixedGrayCode_eq_iff hγ hM C).mpr hsep

/-- For every self-dual $\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$, if $M M^T = \gamma
I_2$ with $\gamma \ne 0$, then $\varphi_M(\mathcal{C})$ is self-dual. -/
theorem isSelfDual_mixedGrayCode_of_isMixedSelfDual {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) F}
    {γ : F} (hγ : γ ≠ 0) (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F))
    {C : MixedLinearCode F α β} (hC : IsMixedSelfDual C) :
    (mixedGrayCode M C).IsSelfDual := by
  have hsep := isSeparableMixedCode_of_isMixedSelfDual hC
  rw [Submodule.isSelfDual_iff, euclideanDual_mixedGrayCode_of_isSeparable hγ hM hsep]
  change C = mixedDual C at hC; rw [← hC]

/-- When $\mathcal{C}$ is separable and $M M^T = \gamma I_2$ with $\gamma \ne 0$, $\mathcal{C}$
is self-dual if and only if $\varphi_M(\mathcal{C})$ is self-dual. -/
theorem isMixedSelfDual_iff_isSelfDual_mixedGrayCode {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) F}
    {γ : F} (hγ : γ ≠ 0) (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F))
    {C : MixedLinearCode F α β} (hsep : IsSeparableMixedCode C) :
    IsMixedSelfDual C ↔ (mixedGrayCode M C).IsSelfDual := by
  have hdet : IsUnit M.det := isUnit_det_of_mul_transpose_eq_smul hγ.isUnit hM
  change (C = mixedDual C) ↔ _
  rw [Submodule.isSelfDual_iff,
    euclideanDual_mixedGrayCode_of_isSeparable hγ hM hsep, mixedGrayCode_inj hdet]

/-- When $\mathcal{C}$ is separable and $M M^T = \gamma I_2$ with $\gamma \ne 0$, $\mathcal{C}$
is dual-containing if and only if $\varphi_M(\mathcal{C})$ is dual-containing. -/
theorem isMixedDualContaining_iff_euclideanDual_le_mixedGrayCode {α β : ℕ}
    {M : Matrix (Fin 2) (Fin 2) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F))
    {C : MixedLinearCode F α β} (hsep : IsSeparableMixedCode C) :
    IsMixedDualContaining C ↔ (mixedGrayCode M C).euclideanDual ≤ mixedGrayCode M C := by
  have hdet : IsUnit M.det := isUnit_det_of_mul_transpose_eq_smul hγ.isUnit hM
  change (mixedDual C ≤ C) ↔ _
  rw [euclideanDual_mixedGrayCode_of_isSeparable hγ hM hsep, mixedGrayCode_le_iff hdet]

end FieldDuality

end Duality

/-! ### 5. Skew cyclicity of component codes and structural decomposition -/

section Decomposition

section CommRing

variable {R : Type*} [CommRing R]

/-- For every $\mathbb{F}_q\mathcal{R}$-skew cyclic code $\mathcal{C}$, its first projection
$\mathcal{C}' = \mathcal{C}_\alpha$ is a $\Theta$-skew cyclic code of length $\alpha$ over $R$.
-/
theorem isSkewCyclicCode_mixedProjAlpha {α β : ℕ} {Θ : R →+* R}
    {C : MixedLinearCode R α β} (hC : IsMixedSkewCyclicCode Θ C) :
    IsSkewCyclicCode Θ (mixedProjAlpha C) := by
  intro x hx
  obtain ⟨y, hy⟩ := mem_mixedProjAlpha_iff.mp hx
  exact mem_mixedProjAlpha_iff.mpr ⟨_, hC (x, y) hy⟩

/-- For every $\mathbb{F}_q\mathcal{R}$-skew cyclic code $\mathcal{C}$, the first component
code $\mathcal{C}_1$ of $\mathcal{C}_\beta$ is a $\Theta$-skew cyclic code of length $\beta$
over $R$. -/
theorem isSkewCyclicCode_ringCodeComp1_mixedProjBeta {α β : ℕ} {Θ : R →+* R}
    {C : MixedLinearCode R α β} (hC : IsMixedSkewCyclicCode Θ C) :
    IsSkewCyclicCode Θ (ringCodeComp1 (mixedProjBeta C)) := by
  intro a ha; rw [mem_ringCodeComp1_iff] at ha ⊢
  have hshift := isSkewCyclicCode_mixedProjBeta Θ hC _ ha
  rwa [skewShift_wordOfIdemp, skewShift_zero] at hshift

/-- For every $\mathbb{F}_q\mathcal{R}$-skew cyclic code $\mathcal{C}$, the second component
code $\mathcal{C}_2$ of $\mathcal{C}_\beta$ is a $\Theta$-skew cyclic code of length $\beta$
over $R$. -/
theorem isSkewCyclicCode_ringCodeComp2_mixedProjBeta {α β : ℕ} {Θ : R →+* R}
    {C : MixedLinearCode R α β} (hC : IsMixedSkewCyclicCode Θ C) :
    IsSkewCyclicCode Θ (ringCodeComp2 (mixedProjBeta C)) := by
  intro d hd; rw [mem_ringCodeComp2_iff] at hd ⊢
  have hshift := isSkewCyclicCode_mixedProjBeta Θ hC _ hd
  rwa [skewShift_wordOfIdemp, skewShift_zero] at hshift

end CommRing

section FieldDecomposition

variable {F : Type*} [Field F]

/-- When $\mathcal{C}$ is separable and $\det M \ne 0$, $\varphi_M(\mathcal{C})$ is $F$-linearly
isomorphic to $\mathcal{C}' \times \mathcal{C}_1 \times \mathcal{C}_2$. -/
noncomputable def mixedGrayCodeEquivComps {α β : ℕ} (M : Matrix (Fin 2) (Fin 2) F)
    (hM : IsUnit M.det) {C : MixedLinearCode F α β} (hsep : IsSeparableMixedCode C) :
    mixedGrayCode M C ≃ₗ[F]
      mixedProjAlpha C × ringCodeComp1 (mixedProjBeta C) × ringCodeComp2 (mixedProjBeta C) :=
  (mixedGrayCodeEquiv M hM C).symm.trans
    ((LinearEquiv.ofEq (C.restrictScalars F)
      ((mixedCodeProd (mixedProjAlpha C) (mixedProjBeta C)).restrictScalars F)
      (congrArg (Submodule.restrictScalars F) hsep)).trans
      (mixedCodeProdEquiv (mixedProjAlpha C) (mixedProjBeta C)))

/-- Equivalence identifying `Fin β × Fin 2` with `Fin β ⊕ Fin β`. -/
def prodFinTwoEquivSum (β : ℕ) : Fin β × Fin 2 ≃ Fin β ⊕ Fin β where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun := Sum.elim (fun j ↦ (j, 0)) (fun j ↦ (j, 1))
  left_inv p := by rcases p with ⟨j, s⟩; fin_cases s <;> rfl
  right_inv x := by rcases x with j | j <;> rfl

/-- Reindexing equivalence identifying `Fin (α + 2 * β)` with `Fin α ⊕ (Fin β ⊕ Fin β)`,
placing the first $\alpha$ coordinates at `Fin.castAdd (2 * β)` and interleaving the two
$\beta$-blocks at `Fin.natAdd α (blockTwoEquiv β (j, 0))` and `(j, 1)`. -/
def mixedGrayReindexEquiv (α β : ℕ) : Fin (α + 2 * β) ≃ Fin α ⊕ (Fin β ⊕ Fin β) :=
  finSumFinEquiv.symm.trans
    (Equiv.sumCongr (Equiv.refl (Fin α)) ((blockTwoEquiv β).symm.trans (prodFinTwoEquivSum β)))

private lemma mixedGrayReindexEquiv_castAdd (α β : ℕ) (i : Fin α) :
    mixedGrayReindexEquiv α β (Fin.castAdd (2 * β) i) = Sum.inl i := by
  simp [mixedGrayReindexEquiv]

private lemma mixedGrayReindexEquiv_natAdd_zero (α β : ℕ) (j : Fin β) :
    mixedGrayReindexEquiv α β (Fin.natAdd α (blockTwoEquiv β (j, 0))) = Sum.inr (Sum.inl j) := by
  simp [mixedGrayReindexEquiv, prodFinTwoEquivSum]

private lemma mixedGrayReindexEquiv_natAdd_one (α β : ℕ) (j : Fin β) :
    mixedGrayReindexEquiv α β (Fin.natAdd α (blockTwoEquiv β (j, 1))) = Sum.inr (Sum.inr j) := by
  simp [mixedGrayReindexEquiv, prodFinTwoEquivSum]

/-- For $M = I_2$ and a separable code $\mathcal{C}$, `mixedGrayCode 1 C` equals the coordinate
reindexing of the direct sum $\mathcal{C}' \otimes \mathcal{C}_1 \otimes \mathcal{C}_2$. -/
theorem mixedGrayCode_one_eq_reindex_directSum {α β : ℕ} {C : MixedLinearCode F α β}
    (hsep : IsSeparableMixedCode C) :
    mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) F) C =
      TauCeti.reindex
        (Submodule.directSum (mixedProjAlpha C)
          (Submodule.directSum (ringCodeComp1 (mixedProjBeta C))
            (ringCodeComp2 (mixedProjBeta C))))
        (mixedGrayReindexEquiv α β) := by
  ext y
  rw [mem_mixedGrayCode_iff, TauCeti.mem_reindex]
  simp only [Submodule.mem_directSum_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    have hl' := hsep ▸ hl
    rw [mem_mixedCodeProd_iff, ringCode_eq_ringCodeFromComps (mixedProjBeta C),
      mem_ringCodeFromComps_iff] at hl'
    refine ⟨Sum.elim l.1 (Sum.elim (fun j ↦ (l.2 j).fst) (fun j ↦ (l.2 j).idempSnd)),
      ⟨hl'.1, hl'.2.1, hl'.2.2⟩, fun k ↦ ?_⟩
    rw [← finSumFinEquiv.apply_symm_apply k]
    rcases finSumFinEquiv.symm k with i | m
    · simp [mixedGrayReindexEquiv_castAdd]
    · rw [← (blockTwoEquiv β).apply_symm_apply m]
      rcases (blockTwoEquiv β).symm m with ⟨j, s⟩
      fin_cases s
      · simp [mixedGrayReindexEquiv_natAdd_zero]
      · simp [mixedGrayReindexEquiv_natAdd_one]
  · rintro ⟨x, ⟨hx1, hx2, hx3⟩, hxy⟩
    refine ⟨(fun i ↦ x (Sum.inl i),
      wordOfIdemp (fun j ↦ x (Sum.inr (Sum.inl j))) (fun j ↦ x (Sum.inr (Sum.inr j)))),
      ?_, ?_⟩
    · rw [hsep, mem_mixedCodeProd_iff, ringCode_eq_ringCodeFromComps (mixedProjBeta C),
        wordOfIdemp_mem_ringCodeFromComps_iff]
      exact ⟨hx1, hx2, hx3⟩
    · ext k
      rw [← finSumFinEquiv.apply_symm_apply k]
      rcases finSumFinEquiv.symm k with i | m
      · simpa [mixedGrayReindexEquiv_castAdd] using hxy (Fin.castAdd (2 * β) i)
      · rw [← (blockTwoEquiv β).apply_symm_apply m]
        rcases (blockTwoEquiv β).symm m with ⟨j, s⟩
        fin_cases s
        · simpa [mixedGrayReindexEquiv_natAdd_zero] using
            hxy (Fin.natAdd α (blockTwoEquiv β (j, 0)))
        · simpa [mixedGrayReindexEquiv_natAdd_one] using
            hxy (Fin.natAdd α (blockTwoEquiv β (j, 1)))

/-- For $M = I_2$ and a separable code $\mathcal{C}$, `mixedGrayCode 1 C` is permutation
equivalent to the direct sum $\mathcal{C}' \otimes \mathcal{C}_1 \otimes \mathcal{C}_2$. -/
theorem isPermutationEquivalent_mixedGrayCode_one_directSum {α β : ℕ}
    {C : MixedLinearCode F α β} (hsep : IsSeparableMixedCode C) :
    TauCeti.IsPermutationEquivalent (mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) F) C)
      (Submodule.directSum (mixedProjAlpha C)
        (Submodule.directSum (ringCodeComp1 (mixedProjBeta C))
          (ringCodeComp2 (mixedProjBeta C)))) := by
  rw [mixedGrayCode_one_eq_reindex_directSum hsep]
  exact TauCeti.isPermutationEquivalent_reindex _ _

/-- When $\det M \ne 0$, the dimension of $\varphi_M(\mathcal{C})$ equals
$\dim \mathcal{C}' + \dim \mathcal{C}_1 + \dim \mathcal{C}_2$ **if and only if** $\mathcal{C}$
is separable. -/
theorem finrank_mixedGrayCode_eq_add_iff {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) F}
    (hM : IsUnit M.det) (C : MixedLinearCode F α β) :
    Module.finrank F (mixedGrayCode M C) =
      Module.finrank F (mixedProjAlpha C) +
        Module.finrank F (ringCodeComp1 (mixedProjBeta C)) +
        Module.finrank F (ringCodeComp2 (mixedProjBeta C)) ↔
      IsSeparableMixedCode C := by
  rw [finrank_mixedGrayCode M hM C, ← finrank_mixedCodeProd,
    isSeparableMixedCode_iff_finrank_eq]

/-- When $\mathcal{C}$ is separable and $\det M \ne 0$,
$\dim_F \varphi_M(\mathcal{C}) = \dim_F \mathcal{C}' + \dim_F \mathcal{C}_1 +
\dim_F \mathcal{C}_2$. -/
theorem finrank_mixedGrayCode_of_isSeparable {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) F}
    (hM : IsUnit M.det) {C : MixedLinearCode F α β} (hsep : IsSeparableMixedCode C) :
    Module.finrank F (mixedGrayCode M C) =
      Module.finrank F (mixedProjAlpha C) +
        Module.finrank F (ringCodeComp1 (mixedProjBeta C)) +
        Module.finrank F (ringCodeComp2 (mixedProjBeta C)) :=
  (finrank_mixedGrayCode_eq_add_iff hM C).mpr hsep

/-- Over a finite field $F$, when $\det M \ne 0$, the cardinality equality
$|\varphi_M(\mathcal{C})| = |\mathcal{C}'||\mathcal{C}_1||\mathcal{C}_2|$ holds **if and only if**
$\mathcal{C}$ is separable. -/
theorem natCard_mixedGrayCode_eq_mul_iff [Finite F] {α β : ℕ} {M : Matrix (Fin 2) (Fin 2) F}
    (hM : IsUnit M.det) (C : MixedLinearCode F α β) :
    Nat.card (mixedGrayCode M C) =
      Nat.card (mixedProjAlpha C) *
        Nat.card (ringCodeComp1 (mixedProjBeta C)) *
        Nat.card (ringCodeComp2 (mixedProjBeta C)) ↔
      IsSeparableMixedCode C := by
  let _ := Fintype.ofFinite F
  have hcard1 : Nat.card (mixedGrayCode M C) = Nat.card F ^ Module.finrank F C := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := mixedGrayCode M C),
      finrank_mixedGrayCode M hM C]
  have hcard2 :
      Nat.card (mixedProjAlpha C) * Nat.card (ringCodeComp1 (mixedProjBeta C)) *
          Nat.card (ringCodeComp2 (mixedProjBeta C)) =
        Nat.card F ^ (Module.finrank F (mixedProjAlpha C) +
            Module.finrank F (ringCodeComp1 (mixedProjBeta C)) +
            Module.finrank F (ringCodeComp2 (mixedProjBeta C))) := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := mixedProjAlpha C),
      Module.natCard_eq_pow_finrank (K := F) (V := ringCodeComp1 (mixedProjBeta C)),
      Module.natCard_eq_pow_finrank (K := F) (V := ringCodeComp2 (mixedProjBeta C)),
      ← pow_add, ← pow_add]
  have hq : 1 < Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hinj : Function.Injective (Nat.card F ^ ·) := fun a b hab ↦ by
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (Nat.ne_of_lt (Nat.pow_lt_pow_right hq h))
    · rfl
    · exact absurd hab.symm (Nat.ne_of_lt (Nat.pow_lt_pow_right hq h))
  rw [hcard1, hcard2, hinj.eq_iff, ← finrank_mixedCodeProd (mixedProjAlpha C) (mixedProjBeta C),
    isSeparableMixedCode_iff_finrank_eq]

/-- Over a finite field $F$, when $\mathcal{C}$ is separable and $\det M \ne 0$,
$|\varphi_M(\mathcal{C})| = |\mathcal{C}'||\mathcal{C}_1||\mathcal{C}_2|$. -/
theorem natCard_mixedGrayCode_of_isSeparable [Finite F] {α β : ℕ}
    {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M.det) {C : MixedLinearCode F α β}
    (hsep : IsSeparableMixedCode C) :
    Nat.card (mixedGrayCode M C) =
      Nat.card (mixedProjAlpha C) *
        Nat.card (ringCodeComp1 (mixedProjBeta C)) *
        Nat.card (ringCodeComp2 (mixedProjBeta C)) :=
  (natCard_mixedGrayCode_eq_mul_iff hM C).mpr hsep

end FieldDecomposition

end Decomposition

/-! ### 6. Benchmark matrix and concrete non-separable counterexamples -/

section Counterexamples

/-- The $2 \times 2$ Hadamard-like Gray-map matrix $\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$
(Section 4, Example 1 and Section 5, Example 2 and Table 1). -/
def benchmarkMatrix (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

@[simp, grind =]
theorem benchmarkMatrix_apply {R : Type*} [Ring R] (i j : Fin 2) :
    benchmarkMatrix R i j = if i = 1 ∧ j = 1 then -1 else 1 := rfl

/-- The $2 \times 2$ matrix `benchmarkMatrix R` satisfies $M M^T = 2 I_2$ over any commutative
ring. -/
theorem benchmarkMatrix_mul_transpose {R : Type*} [CommRing R] :
    benchmarkMatrix R * (benchmarkMatrix R)ᵀ = (2 : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

/-- Over any commutative ring in which `2` is a unit, `benchmarkMatrix R` has unit determinant. -/
theorem isUnit_det_benchmarkMatrix {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    IsUnit (benchmarkMatrix R).det :=
  isUnit_det_of_mul_transpose_eq_smul h2 benchmarkMatrix_mul_transpose

private lemma smul_wordOfIdemp {R : Type*} [CommRing R] {n : ℕ} (s : IdempRing R)
    (v₁ v₂ : Fin n → R) :
    s • wordOfIdemp v₁ v₂ = wordOfIdemp (s.fst • v₁) (s.idempSnd • v₂) := by
  ext j : 1; apply IdempRing.ext_idemp <;> simp

/-- Concrete non-separable $\mathbb{F}_5\mathcal{R}$-skew cyclic code of length `(1, 1)` spanned by
`((1), (ξ₁))`, witnessing that the dual-equality and cardinality-product laws fail without
separability. -/
def nonSeparableZMod5Code : MixedLinearCode (ZMod 5) 1 1 :=
  Submodule.span (IdempRing (ZMod 5))
    {((fun _ ↦ (1 : ZMod 5)), (fun _ ↦ (IdempRing.xi1 : IdempRing (ZMod 5))))}

theorem mem_nonSeparableZMod5Code_iff {l : MixedWord (ZMod 5) 1 1} :
    l ∈ nonSeparableZMod5Code ↔
      ∃ a : ZMod 5, l = ((fun _ ↦ a), (fun _ ↦ a • (IdempRing.xi1 : IdempRing (ZMod 5)))) := by
  rw [nonSeparableZMod5Code, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s.fst, Prod.ext (by ext i; simp) (by ext j : 1; apply IdempRing.ext_idemp <;> simp)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, 0⟩, Prod.ext (by ext i; simp) (by ext j : 1; apply IdempRing.ext_idemp <;> simp)⟩

theorem isMixedSkewCyclicCode_nonSeparableZMod5Code :
    IsMixedSkewCyclicCode (RingHom.id (ZMod 5)) nonSeparableZMod5Code := by
  intro l hl
  have hfix : mixedSkewShift (RingHom.id (ZMod 5)) l = l :=
    Prod.ext (by ext i; exact congrArg l.1 (Subsingleton.elim _ _))
      (by ext j : 1; exact congrArg l.2 (Subsingleton.elim _ _))
  rwa [hfix]

theorem not_isSeparableMixedCode_nonSeparableZMod5Code :
    ¬ IsSeparableMixedCode nonSeparableZMod5Code := by
  intro hsep
  have hgen : ((fun _ ↦ (1 : ZMod 5)), (fun _ ↦ (IdempRing.xi1 : IdempRing (ZMod 5)))) ∈
      nonSeparableZMod5Code := Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨a, ha⟩ := mem_nonSeparableZMod5Code_iff.mp
    ((isSeparableMixedCode_iff_fst_zero_mem nonSeparableZMod5Code).mp hsep _ _ hgen)
  have h1 : (1 : ZMod 5) = a := congrFun (congrArg Prod.fst ha) (0 : Fin 1)
  have hfst : (0 : ZMod 5) = a := by
    have h := congrArg IdempRing.fst (congrFun (congrArg Prod.snd ha) (0 : Fin 1))
    simpa [IdempRing.zero_fst, IdempRing.smul_fst, IdempRing.xi1_fst] using h
  rw [← h1] at hfst
  exact absurd hfst (by decide)

theorem mixedProjAlpha_nonSeparableZMod5Code : mixedProjAlpha nonSeparableZMod5Code = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [mem_mixedProjAlpha_iff]
  exact ⟨fun _ ↦ (x (0 : Fin 1)) • (IdempRing.xi1 : IdempRing (ZMod 5)),
    mem_nonSeparableZMod5Code_iff.mpr
      ⟨x (0 : Fin 1), Prod.ext (by ext i; rw [Subsingleton.elim i (0 : Fin 1)]) rfl⟩⟩

theorem ringCodeComp1_mixedProjBeta_nonSeparableZMod5Code :
    ringCodeComp1 (mixedProjBeta nonSeparableZMod5Code) = ⊤ := by
  rw [eq_top_iff]; intro a _; rw [mem_ringCodeComp1_iff, mem_mixedProjBeta_iff]
  exact ⟨fun _ ↦ a (0 : Fin 1), mem_nonSeparableZMod5Code_iff.mpr ⟨a (0 : Fin 1), Prod.ext rfl
    (by ext j : 1; rw [Subsingleton.elim j (0 : Fin 1)]; apply IdempRing.ext_idemp <;> simp)⟩⟩

theorem ringCodeComp2_mixedProjBeta_nonSeparableZMod5Code :
    ringCodeComp2 (mixedProjBeta nonSeparableZMod5Code) = ⊥ := by
  rw [eq_bot_iff]; intro d hd
  rw [mem_ringCodeComp2_iff, mem_mixedProjBeta_iff] at hd
  obtain ⟨_, hx⟩ := hd; obtain ⟨a, ha⟩ := mem_nonSeparableZMod5Code_iff.mp hx
  have h0 : d (0 : Fin 1) = 0 := by
    simpa using congrArg IdempRing.idempSnd (congrFun (congrArg Prod.snd ha) (0 : Fin 1))
  rw [Submodule.mem_bot]; ext j; rw [Subsingleton.elim j (0 : Fin 1), h0, Pi.zero_apply]

theorem finrank_nonSeparableZMod5Code : Module.finrank (ZMod 5) nonSeparableZMod5Code = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e : (ZMod 5) ≃ₗ[ZMod 5] nonSeparableZMod5Code.restrictScalars (ZMod 5) :=
    { toFun := fun a ↦
        ⟨((fun _ ↦ a), (fun _ ↦ a • IdempRing.xi1)), mem_nonSeparableZMod5Code_iff.mpr ⟨a, rfl⟩⟩
      invFun := fun l ↦ l.1.1 (0 : Fin 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun l ↦ by
        apply Subtype.ext; obtain ⟨a, ha⟩ := mem_nonSeparableZMod5Code_iff.mp l.2
        have h1 : l.1.1 (0 : Fin 1) = a := congrFun (congrArg Prod.fst ha) (0 : Fin 1)
        change ((fun _ ↦ l.1.1 (0 : Fin 1)), (fun _ ↦ l.1.1 (0 : Fin 1) • IdempRing.xi1)) = l.1
        rw [h1, ha]
      map_add' := fun a b ↦ Subtype.ext (Prod.ext rfl (by ext j : 1; simp [add_smul]))
      map_smul' := fun c a ↦ Subtype.ext (Prod.ext rfl (by ext j : 1; simp [smul_smul])) }
  change Module.finrank (ZMod 5) (nonSeparableZMod5Code.restrictScalars (ZMod 5)) = 1
  rw [← e.finrank_eq, Module.finrank_self]

/-- On `nonSeparableZMod5Code`, $\varphi_1(\mathcal{C}^\perp) \ne \varphi_1(\mathcal{C})^\perp$:
the left-hand side has dimension $1$, while the right-hand side has dimension $2$. -/
theorem mixedGrayCode_mixedDual_ne_euclideanDual_nonSeparableZMod5Code :
    mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (mixedDual nonSeparableZMod5Code) ≠
      (mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
        nonSeparableZMod5Code).euclideanDual := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h1 : Module.finrank (ZMod 5)
      (mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) (mixedDual nonSeparableZMod5Code)) =
      1 := by
    rw [finrank_mixedGrayCode _ (by simp), finrank_mixedDual, finrank_mixedCodeProd,
      mixedProjAlpha_nonSeparableZMod5Code, ringCodeComp1_mixedProjBeta_nonSeparableZMod5Code,
      ringCodeComp2_mixedProjBeta_nonSeparableZMod5Code]; simp
  have h2 : Module.finrank (ZMod 5)
      (mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
        nonSeparableZMod5Code).euclideanDual = 2 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual
      (mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) nonSeparableZMod5Code)
    rw [Fintype.card_fin, finrank_mixedGrayCode _ (by simp),
      finrank_nonSeparableZMod5Code] at hsum; omega
  intro heq
  have hfin := congrArg (fun D : LinearCode (ZMod 5) (Fin 3) ↦ Module.finrank (ZMod 5) D) heq
  rw [h1, h2] at hfin; exact absurd hfin (by decide)

/-- On `nonSeparableZMod5Code`, $|\varphi_1(\mathcal{C})| = 5 \ne 25 =
|\mathcal{C}'||\mathcal{C}_1||\mathcal{C}_2|$. -/
theorem natCard_nonSeparableZMod5Code_ne_prod :
    Nat.card (mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) nonSeparableZMod5Code) = 5 ∧
      Nat.card (mixedProjAlpha nonSeparableZMod5Code) *
          Nat.card (ringCodeComp1 (mixedProjBeta nonSeparableZMod5Code)) *
          Nat.card (ringCodeComp2 (mixedProjBeta nonSeparableZMod5Code)) = 25 ∧
      Nat.card (mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) nonSeparableZMod5Code) ≠
        Nat.card (mixedProjAlpha nonSeparableZMod5Code) *
          Nat.card (ringCodeComp1 (mixedProjBeta nonSeparableZMod5Code)) *
          Nat.card (ringCodeComp2 (mixedProjBeta nonSeparableZMod5Code)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hL :
      Nat.card (mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) nonSeparableZMod5Code) = 5 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 5), finrank_mixedGrayCode _ (by simp),
      finrank_nonSeparableZMod5Code, Nat.card_zmod]; norm_num
  have hR :
      Nat.card (mixedProjAlpha nonSeparableZMod5Code) *
          Nat.card (ringCodeComp1 (mixedProjBeta nonSeparableZMod5Code)) *
          Nat.card (ringCodeComp2 (mixedProjBeta nonSeparableZMod5Code)) = 25 := by
    rw [mixedProjAlpha_nonSeparableZMod5Code, ringCodeComp1_mixedProjBeta_nonSeparableZMod5Code,
      ringCodeComp2_mixedProjBeta_nonSeparableZMod5Code,
      Module.natCard_eq_pow_finrank (K := ZMod 5) (V := (⊤ : LinearCode (ZMod 5) (Fin 1))),
      Module.natCard_eq_pow_finrank (K := ZMod 5) (V := (⊥ : LinearCode (ZMod 5) (Fin 1))),
      Nat.card_zmod]; simp
  exact ⟨hL, hR, by omega⟩

/-- Coupled mixed code $\{(x, \xi_1 (c \cdot x) + \xi_2 b) \mid x \in R^2,\, b \in B\}$ of
length `(2, 2)` parameterized by $c \in R$ and $B \subseteq R^2$. -/
def coupledMixedCodeTwo {R : Type*} [CommRing R] (c : R) (B : LinearCode R (Fin 2)) :
    MixedLinearCode R 2 2 where
  carrier := {l : MixedWord R 2 2 |
    ∃ (x : Fin 2 → R) (b : Fin 2 → R), b ∈ B ∧ l = (x, wordOfIdemp (c • x) b)}
  zero_mem' := ⟨0, 0, B.zero_mem, by ext <;> simp⟩
  add_mem' := by
    rintro l₁ l₂ ⟨x₁, b₁, hb₁, rfl⟩ ⟨x₂, b₂, hb₂, rfl⟩
    refine ⟨x₁ + x₂, b₁ + b₂, B.add_mem hb₁ hb₂, Prod.ext rfl ?_⟩
    change wordOfIdemp (c • x₁) b₁ + wordOfIdemp (c • x₂) b₂ =
      wordOfIdemp (c • (x₁ + x₂)) (b₁ + b₂)
    rw [smul_add, wordOfIdemp_add]
  smul_mem' s := by
    rintro l ⟨x, b, hb, rfl⟩
    refine ⟨s.fst • x, s.idempSnd • b, B.smul_mem s.idempSnd hb, Prod.ext rfl ?_⟩
    change s • wordOfIdemp (c • x) b = wordOfIdemp (c • s.fst • x) (s.idempSnd • b)
    rw [smul_wordOfIdemp, smul_comm s.fst c x]

private lemma coupledMixedCodeTwo_isSelfDual {F : Type*} [Field F] (c : F)
    (B : LinearCode F (Fin 2)) (hc : 1 + c * c = 0) (hB_orth : B.IsSelfOrthogonal)
    (hB_dim : Module.finrank F B = 1) :
    (mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) F) (coupledMixedCodeTwo c B)).IsSelfDual := by
  rw [Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) F) * (1 : Matrix (Fin 2) (Fin 2) F)ᵀ =
      (1 : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by simp
  constructor
  · rw [Submodule.isSelfOrthogonal_iff]
    rintro u hu v hv; rw [mem_mixedGrayCode_iff] at hu hv
    obtain ⟨l, ⟨x, b, hb, rfl⟩, rfl⟩ := hu; obtain ⟨l', ⟨x', b', hb', rfl⟩, rfl⟩ := hv
    rw [dotProduct_mixedGrayMap_of_mul_transpose h1]
    simp only [eta_fst_wordOfIdemp, eta_idempSnd_wordOfIdemp, one_mul]
    have hxx : x ⬝ᵥ x' + (c • x) ⬝ᵥ (c • x') = 0 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← one_add_mul,
        hc, zero_mul]
    rw [← add_assoc, hxx, zero_add, (Submodule.isSelfOrthogonal_iff.mp hB_orth) b hb b' hb']
  · let e : ((Fin 2 → F) × B) ≃ₗ[F] (coupledMixedCodeTwo c B).restrictScalars F :=
      { toFun := fun p ↦ ⟨(p.1, wordOfIdemp (c • p.1) p.2.1), ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
        invFun := fun l ↦ (l.1.1, ⟨fun j ↦ (l.1.2 j).idempSnd, by
          obtain ⟨x, b, hb, hl⟩ := l.2
          have hb' : (fun j ↦ (l.1.2 j).idempSnd) = b := by
            rw [hl]; exact eta_idempSnd_wordOfIdemp (c • x) b
          rwa [hb']⟩)
        left_inv := fun p ↦ Prod.ext rfl (Subtype.ext (by ext j; simp))
        right_inv := fun ⟨l, hl⟩ ↦ Subtype.ext (by
          obtain ⟨x, b, _, rfl⟩ := hl
          exact Prod.ext rfl (by ext j : 1; apply IdempRing.ext_idemp <;> simp))
        map_add' := fun p₁ p₂ ↦ Subtype.ext (Prod.ext rfl (by
          change wordOfIdemp (c • (p₁.1 + p₂.1)) (p₁.2.1 + p₂.2.1) =
            wordOfIdemp (c • p₁.1) p₁.2.1 + wordOfIdemp (c • p₂.1) p₂.2.1
          rw [smul_add, wordOfIdemp_add]))
        map_smul' := fun a p ↦ Subtype.ext (Prod.ext rfl (by
          change wordOfIdemp (c • a • p.1) (a • p.2.1) = a • wordOfIdemp (c • p.1) p.2.1
          rw [smul_comm c a p.1, wordOfIdemp_smul])) }
    have hfinC : Module.finrank F (coupledMixedCodeTwo c B) = 3 := by
      change Module.finrank F ((coupledMixedCodeTwo c B).restrictScalars F) = 3
      rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, hB_dim]
    rw [finrank_mixedGrayCode _ (by simp), hfinC, Fintype.card_fin]

private lemma coupledMixedCodeTwo_not_isMixedSelfDual {R : Type*} [CommRing R] (c : R)
    (hc : c ≠ 0) (B : LinearCode R (Fin 2)) : ¬ IsMixedSelfDual (coupledMixedCodeTwo c B) := by
  intro hsd
  have hsep := isSeparableMixedCode_of_isMixedSelfDual hsd
  have hmem : (Pi.single (0 : Fin 2) (1 : R),
      wordOfIdemp (c • Pi.single (0 : Fin 2) (1 : R)) 0) ∈ coupledMixedCodeTwo c B :=
    ⟨Pi.single 0 1, 0, B.zero_mem, rfl⟩
  obtain ⟨x, b, _, hx⟩ := (isSeparableMixedCode_iff_fst_zero_mem
    (coupledMixedCodeTwo c B)).mp hsep _ _ hmem
  have h1 : x = Pi.single 0 1 := (congrArg Prod.fst hx).symm
  have h2 : wordOfIdemp (c • x) b = 0 := (congrArg Prod.snd hx).symm
  exact hc (by simpa [h1] using congrArg IdempRing.fst (congrFun h2 0))

/-- Non-separable $\mathbb{F}_2\mathcal{R}$-skew cyclic code of length `(2, 2)` defined by
$\{(x, \xi_1 x + \xi_2 b) \mid x \in \mathbb{F}_2^2,\, b \in \mathrm{span}\{(1, 1)\}\}$:
its Gray image $\varphi_1(\mathcal{C})$ is self-dual, yet $\mathcal{C}$ is not self-dual. -/
def nonSelfDualSelfDualGrayZMod2Code : MixedLinearCode (ZMod 2) 2 2 :=
  coupledMixedCodeTwo (1 : ZMod 2)
    (Submodule.span (ZMod 2) ({![(1 : ZMod 2), 1]} : Set (Fin 2 → ZMod 2)))

theorem isMixedSkewCyclicCode_nonSelfDualSelfDualGrayZMod2Code :
    IsMixedSkewCyclicCode (RingHom.id (ZMod 2)) nonSelfDualSelfDualGrayZMod2Code := by
  rintro l ⟨x, b, hb, rfl⟩
  have hshift_b : skewShift (RingHom.id (ZMod 2)) 2 b ∈
      Submodule.span (ZMod 2) ({![(1 : ZMod 2), 1]} : Set (Fin 2 → ZMod 2)) := by
    rw [Submodule.mem_span_singleton] at hb ⊢
    obtain ⟨c, rfl⟩ := hb; exact ⟨c, by ext i; fin_cases i <;> rfl⟩
  refine ⟨skewShift (RingHom.id (ZMod 2)) 2 x, skewShift (RingHom.id (ZMod 2)) 2 b, hshift_b, ?_⟩
  apply Prod.ext rfl; simp

theorem isSelfDual_mixedGrayCode_nonSelfDualSelfDualGrayZMod2Code :
    (mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))
      nonSelfDualSelfDualGrayZMod2Code).IsSelfDual := by
  refine coupledMixedCodeTwo_isSelfDual 1 _ rfl ?_ ?_
  · rw [Submodule.isSelfOrthogonal_iff]; rintro u hu v hv
    rw [Submodule.mem_span_singleton] at hu hv
    obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
    have hdot : ![(1 : ZMod 2), 1] ⬝ᵥ ![(1 : ZMod 2), 1] = 0 := by
      simp [dotProduct, Fin.sum_univ_two]; rfl
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot, mul_zero, mul_zero]
  · exact finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 0))

theorem not_isMixedSelfDual_nonSelfDualSelfDualGrayZMod2Code :
    ¬ IsMixedSelfDual nonSelfDualSelfDualGrayZMod2Code :=
  coupledMixedCodeTwo_not_isMixedSelfDual 1 one_ne_zero _

/-- The $\mathbb{F}_5\mathcal{R}$-linear code of length `(2, 2)` defined by
$\{(x, \xi_1 (2x) + \xi_2 b) \mid x \in \mathbb{F}_5^2,\, b \in \mathrm{span}\{(1, 2)\}\}$
also has self-dual Gray image $\varphi_1(\mathcal{C})$ without being self-dual, though it is
linear rather than skew cyclic (since $(2, 1) \notin \mathrm{span}\{(1, 2)\}$ over $\mathbb{F}_5$).
-/
def nonSelfDualSelfDualGrayZMod5Code : MixedLinearCode (ZMod 5) 2 2 :=
  coupledMixedCodeTwo (2 : ZMod 5)
    (Submodule.span (ZMod 5) ({![(1 : ZMod 5), 2]} : Set (Fin 2 → ZMod 5)))

theorem isSelfDual_mixedGrayCode_nonSelfDualSelfDualGrayZMod5Code :
    (mixedGrayCode (1 : Matrix (Fin 2) (Fin 2) (ZMod 5))
      nonSelfDualSelfDualGrayZMod5Code).IsSelfDual := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine coupledMixedCodeTwo_isSelfDual 2 _ rfl ?_ ?_
  · rw [Submodule.isSelfOrthogonal_iff]; rintro u hu v hv
    rw [Submodule.mem_span_singleton] at hu hv
    obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
    have hdot : ![(1 : ZMod 5), 2] ⬝ᵥ ![(1 : ZMod 5), 2] = 0 := by
      simp [dotProduct, Fin.sum_univ_two]; rfl
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot, mul_zero, mul_zero]
  · exact finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 0))

theorem not_isMixedSelfDual_nonSelfDualSelfDualGrayZMod5Code :
    ¬ IsMixedSelfDual nonSelfDualSelfDualGrayZMod5Code :=
  coupledMixedCodeTwo_not_isMixedSelfDual 2 (by decide) _

theorem not_isMixedSkewCyclicCode_nonSelfDualSelfDualGrayZMod5Code :
    ¬ IsMixedSkewCyclicCode (RingHom.id (ZMod 5)) nonSelfDualSelfDualGrayZMod5Code := by
  intro hsc
  have hc : (0, wordOfIdemp 0 ![(1 : ZMod 5), 2]) ∈ nonSelfDualSelfDualGrayZMod5Code :=
    ⟨0, ![(1 : ZMod 5), 2], Submodule.subset_span (Set.mem_singleton _), by simp⟩
  obtain ⟨x, b, hb, hx⟩ := hsc _ hc
  have hb' : b = ![(2 : ZMod 5), 1] := by
    ext i
    have hi := congrArg IdempRing.idempSnd (congrFun (congrArg Prod.snd hx) i)
    simp only [mixedSkewShift_snd, skewShift_apply, IdempRing.liftEnd_idempSnd,
      wordOfIdemp_apply, IdempRing.ofIdemp_idempSnd, RingHom.id_apply] at hi
    fin_cases i
    · exact hi.symm
    · exact hi.symm
  rw [hb', Submodule.mem_span_singleton] at hb
  obtain ⟨c, hc'⟩ := hb
  have hc0 : c = 2 := by simpa using congrFun hc' 0
  have hc1 : c * 2 = 1 := by simpa using congrFun hc' 1
  rw [hc0] at hc1
  exact absurd hc1 (by decide)

end Counterexamples

end Papers.arxiv_2305_10404
