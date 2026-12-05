module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François-Marie Le Régent and Pierre Rouchon, "Heisenberg formulation of adiabatic elimination for
open quantum systems with two time-scales", arXiv:2303.17308 (v2),
https://arxiv.org/abs/2303.17308. Original paper copyright (c) 2023 François-Marie Le Régent and
Pierre Rouchon, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_17308.TwoScaleGKSL
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Quasi-Equilibrium Bases, Invariant Operators, and Fast Subspace

Orthonormal Hermitian bases $(\mathbf{S}_d)_{d=1}^{\bar{d}}$ of $\mathcal{D}_0 =
\mathrm{range}(\overline{\mathcal{K}}_0)$, associated Heisenberg invariant operators
$\mathbf{J}_d = \overline{\mathcal{K}}_0^*(\mathbf{S}_d)$, spectral decomposition
$\overline{\mathcal{K}}_0(\rho_0) = \sum_{d=1}^{\bar{d}} \mathrm{Tr}(\mathbf{J}_d \rho_0)
\mathbf{S}_d$, and the unperturbed fast invariant subspace $\mathcal{F}_0 = \ker
\overline{\mathcal{K}}_0$.

## Main declarations

- `Papers.«arxiv-2303.17308».HermitianQuasiBasis`: orthonormal Hermitian basis
  $(\mathbf{S}_d)_{d=1}^{\bar{d}}$ of $\mathcal{D}_0$.
- `Papers.«arxiv-2303.17308».TwoScaleGKSL.exists_hermitianQuasiBasis_nonempty`,
  `Papers.«arxiv-2303.17308».TwoScaleGKSL.canonicalBasis`: existence of a positive-dimensional
  orthonormal Hermitian basis of $\mathcal{D}_0$.
- `Papers.«arxiv-2303.17308».HermitianQuasiBasis.J`,
  `Papers.«arxiv-2303.17308».HermitianQuasiBasis.trace_J_mul_S`,
  `Papers.«arxiv-2303.17308».HermitianQuasiBasis.k0Bar_eq_sum`,
  `Papers.«arxiv-2303.17308».HermitianQuasiBasis.k0BarAdj_eq_sum`: invariant operators
  $\mathbf{J}_d$ and spectral expansions of $\overline{\mathcal{K}}_0$ and
  $\overline{\mathcal{K}}_0^*$.
- `Papers.«arxiv-2303.17308».HermitianQuasiBasis.fastSubspace0`,
  `Papers.«arxiv-2303.17308».HermitianQuasiBasis.fastSubspace0_eq_ker_k0Bar`,
  `Papers.«arxiv-2303.17308».HermitianQuasiBasis.norm_superopExp_le_of_mem_fastSubspace0`:
  unperturbed fast invariant subspace $\mathcal{F}_0$ and exponential decay.

## Source correspondence

Cites Section 2.2 (`\label{sec:slowfastdyn}`, lines 205–220) of
`main.tex` (`arXiv:2303.17308v2`), Eq. `\eqref{eq:cK0}`. See `README.md#formalization-notes` for
Section 4.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17308

open scoped Matrix ComplexOrder

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
  Matrix.frobeniusTopologicalSpace Matrix.frobeniusCompleteSpace

/-! ### Hermitian trace identities -/

section HermitianTrace

/-- For two Hermitian matrices $A, B$, $\mathrm{Tr}(AB)$ has vanishing imaginary part. -/
theorem trace_mul_im_eq_zero_of_isHermitian {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  change star (A * B).trace = (A * B).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]

/-- For a Hermitian matrix $\rho$, $\mathrm{Tr}(\rho^2)$ is a nonnegative real number equal to
$\|\rho\|_F^2$, so $\|\rho\|_F = \sqrt{\mathrm{Re}\,\mathrm{Tr}(\rho^2)}$. -/
theorem norm_eq_sqrt_re_trace_mul_self_of_isHermitian {n : Type*} [Fintype n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    ‖ρ‖ = Real.sqrt (((ρ * ρ).trace).re) := by
  rw [trace_mul_self_eq_norm_sq_of_isHermitian hρ, Complex.ofReal_re,
    Real.sqrt_sq (norm_nonneg ρ)]

end HermitianTrace

/-! ### Orthonormal Hermitian basis of $\mathcal{D}_0$ and invariant operators $\mathbf{J}_d$ -/

/-- An orthonormal basis $(\mathbf{S}_d)_{d=1}^{\bar{d}}$ of the quasi-equilibrium subspace
$\mathcal{D}_0 = \mathrm{range}(\overline{\mathcal{K}}_0)$ consisting of $\bar{d}$ Hermitian
operators satisfying $\mathrm{Tr}(\mathbf{S}_d \mathbf{S}_{d'}) = \delta_{d, d'}$
(Section 2.2 of `arXiv:2303.17308v2`). -/
structure HermitianQuasiBasis (G : TwoScaleGKSL) where
  /-- Dimension $\bar{d} = \dim \mathcal{D}_0$ of the slow quasi-equilibrium subspace. -/
  dBar : ℕ
  /-- Basis operators $\mathbf{S}_1, \ldots, \mathbf{S}_{\bar{d}}$. -/
  S : Fin dBar → Matrix G.n G.n ℂ
  /-- Each $\mathbf{S}_d$ belongs to $\mathcal{D}_0 = \mathrm{range}(\overline{\mathcal{K}}_0)$. -/
  mem_range : ∀ d, S d ∈ LinearMap.range G.k0Bar
  /-- Each $\mathbf{S}_d$ is Hermitian. -/
  isHermitian : ∀ d, (S d).IsHermitian
  /-- Trace orthonormality $\mathrm{Tr}(\mathbf{S}_d \mathbf{S}_{d'}) = \delta_{d, d'}$. -/
  trace_mul : ∀ d d', (S d * S d').trace = if d = d' then 1 else 0
  /-- Completeness: $\mathrm{span}_{\mathbb{C}}\{\mathbf{S}_1, \ldots, \mathbf{S}_{\bar{d}}\} =
  \mathcal{D}_0$. -/
  span_eq : Submodule.span ℂ (Set.range S) = LinearMap.range G.k0Bar

namespace TwoScaleGKSL

variable (G : TwoScaleGKSL)

section CanonicalBasisConstruction

open scoped InnerProductSpace

private structure HermSlowVec (G : TwoScaleGKSL) where
  val : Matrix G.n G.n ℂ
  isHerm : val.IsHermitian
  mem : val ∈ LinearMap.range G.k0Bar

private lemma HermSlowVec.ext {x y : HermSlowVec G} (h : x.val = y.val) :
    x = y := by
  cases x; cases y; cases h; rfl

private local instance instAddCommGroupHermSlowVec :
    AddCommGroup (HermSlowVec G) where
  zero := ⟨0, Matrix.isHermitian_zero, Submodule.zero_mem _⟩
  add x y := ⟨x.val + y.val, x.isHerm.add y.isHerm, Submodule.add_mem _ x.mem y.mem⟩
  neg x := ⟨-x.val, x.isHerm.neg, Submodule.neg_mem _ x.mem⟩
  nsmul n x := ⟨(n : ℂ) • x.val, by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, RCLike.star_def,
      map_mul, map_natCast]
    rw [← RCLike.star_def, Matrix.IsHermitian.ext_iff.mp x.isHerm i j],
    Submodule.smul_mem _ (n : ℂ) x.mem⟩
  zsmul z x := ⟨(z : ℂ) • x.val, by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, RCLike.star_def,
      map_mul, map_intCast]
    rw [← RCLike.star_def, Matrix.IsHermitian.ext_iff.mp x.isHerm i j],
    Submodule.smul_mem _ (z : ℂ) x.mem⟩
  add_assoc x y z := HermSlowVec.ext G (add_assoc x.val y.val z.val)
  zero_add x := HermSlowVec.ext G (zero_add x.val)
  add_zero x := HermSlowVec.ext G (add_zero x.val)
  neg_add_cancel x := HermSlowVec.ext G (neg_add_cancel x.val)
  add_comm x y := HermSlowVec.ext G (add_comm x.val y.val)
  nsmul_zero x := HermSlowVec.ext G (by change ((0 : ℕ) : ℂ) • x.val = 0; simp)
  nsmul_succ n x := HermSlowVec.ext G (by
    change ((n + 1 : ℕ) : ℂ) • x.val = (n : ℂ) • x.val + x.val
    push_cast; rw [add_smul, one_smul])
  zsmul_zero' x := HermSlowVec.ext G (by change ((0 : ℤ) : ℂ) • x.val = 0; simp)
  zsmul_succ' n x := HermSlowVec.ext G (by
    change ((n.succ : ℤ) : ℂ) • x.val = ((n : ℤ) : ℂ) • x.val + x.val
    push_cast; rw [add_smul, one_smul])
  zsmul_neg' n x := HermSlowVec.ext G (by
    change ((Int.negSucc n : ℤ) : ℂ) • x.val = -(((n + 1 : ℕ) : ℂ) • x.val)
    rw [Int.cast_negSucc, neg_smul, Nat.cast_add, Nat.cast_one])

private local instance instModuleHermSlowVec : Module ℝ (HermSlowVec G) where
  smul r x := ⟨(r : ℂ) • x.val, by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, RCLike.star_def,
      map_mul, Complex.conj_ofReal]
    rw [← RCLike.star_def, Matrix.IsHermitian.ext_iff.mp x.isHerm i j],
    Submodule.smul_mem _ (r : ℂ) x.mem⟩
  one_smul x := HermSlowVec.ext G (by change (1 : ℂ) • x.val = x.val; simp)
  mul_smul r s x := HermSlowVec.ext G (by
    change ((r * s : ℝ) : ℂ) • x.val = (r : ℂ) • (s : ℂ) • x.val
    push_cast; rw [mul_smul])
  smul_zero r := HermSlowVec.ext G (by change (r : ℂ) • (0 : Matrix G.n G.n ℂ) = 0; simp)
  smul_add r x y := HermSlowVec.ext G (by
    change (r : ℂ) • (x.val + y.val) = (r : ℂ) • x.val + (r : ℂ) • y.val
    rw [smul_add])
  add_smul r s x := HermSlowVec.ext G (by
    change ((r + s : ℝ) : ℂ) • x.val = (r : ℂ) • x.val + (s : ℂ) • x.val
    push_cast; rw [add_smul])
  zero_smul x := HermSlowVec.ext G (by change ((0 : ℝ) : ℂ) • x.val = 0; simp)

@[instance_reducible]
private def hermSlowCore : InnerProductSpace.Core ℝ (HermSlowVec G) where
  inner x y := ((x.val * y.val).trace).re
  conj_inner_symm x y := by
    change (starRingEnd ℝ) ((y.val * x.val).trace).re = ((x.val * y.val).trace).re
    rw [starRingEnd_apply, star_trivial, Matrix.trace_mul_comm]
  re_inner_nonneg x := by
    change 0 ≤ ((x.val * x.val).trace).re
    rw [trace_mul_self_eq_norm_sq_of_isHermitian x.isHerm, Complex.ofReal_re]
    exact sq_nonneg _
  add_left x y z := by
    change (((x.val + y.val) * z.val).trace).re =
      ((x.val * z.val).trace).re + ((y.val * z.val).trace).re
    rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  smul_left x y r := by
    change (((r : ℂ) • x.val * y.val).trace).re = (RingHom.id ℝ r) * ((x.val * y.val).trace).re
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, RingHom.id_apply]
  definite x hx := by
    change ((x.val * x.val).trace).re = 0 at hx
    rw [trace_mul_self_eq_norm_sq_of_isHermitian x.isHerm, Complex.ofReal_re,
      sq_eq_zero_iff, norm_eq_zero] at hx
    exact HermSlowVec.ext G hx

private local instance instNormedAddCommGroupHermSlowVec :
    NormedAddCommGroup (HermSlowVec G) :=
  (G.hermSlowCore).toNormedAddCommGroup

private local instance instInnerProductSpaceHermSlowVec :
    InnerProductSpace ℝ (HermSlowVec G) :=
  InnerProductSpace.ofCore (G.hermSlowCore).toCore

private def hermSlowValLM : HermSlowVec G →ₗ[ℝ] Matrix G.n G.n ℂ where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := by simp; rfl

private local instance instFiniteDimensionalHermSlowVec :
    FiniteDimensional ℝ (HermSlowVec G) :=
  FiniteDimensional.of_injective G.hermSlowValLM fun _ _ h ↦ HermSlowVec.ext G h

private lemma val_sum_hermSlowVec {ι : Type*} (s : Finset ι) (f : ι → HermSlowVec G) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih

/-- Existence of a positive-dimensional orthonormal Hermitian basis of $\mathcal{D}_0$. -/
theorem exists_hermitianQuasiBasis_nonempty :
    ∃ B : HermitianQuasiBasis G, 0 < B.dBar := by
  classical
  let b := stdOrthonormalBasis ℝ (HermSlowVec G)
  let S : Fin _ → Matrix G.n G.n ℂ := fun d ↦ (b d).val
  have hmem : ∀ d, S d ∈ LinearMap.range G.k0Bar := fun d ↦ (b d).mem
  have hherm : ∀ d, (S d).IsHermitian := fun d ↦ (b d).isHerm
  have htr : ∀ d d', (S d * S d').trace = if d = d' then 1 else 0 := by
    intro d d'
    have hinner : ((S d * S d').trace).re = ⟪b d, b d'⟫_ℝ := rfl
    have him : (S d * S d').trace.im = 0 :=
      trace_mul_im_eq_zero_of_isHermitian (hherm d) (hherm d')
    by_cases hdd : d = d'
    · subst hdd
      have hself : ⟪b d, b d⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one d, one_pow]
      apply Complex.ext
      · rw [hinner, hself]; simp
      · rw [him]; simp
    · have hzero : ⟪b d, b d'⟫_ℝ = 0 := b.orthonormal.inner_eq_zero hdd
      apply Complex.ext
      · rw [hinner, hzero]; simp [hdd]
      · rw [him]; simp [hdd]
  have hspan : Submodule.span ℂ (Set.range S) = LinearMap.range G.k0Bar := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun X hX ↦ ?_
    · rintro _ ⟨d, rfl⟩; exact hmem d
    · let H₁ : Matrix G.n G.n ℂ := (1 / 2 : ℂ) • (X + Xᴴ)
      let H₂ : Matrix G.n G.n ℂ := (-Complex.I / 2 : ℂ) • (X - Xᴴ)
      obtain ⟨Y, rfl⟩ := hX
      have hH₁_isHerm : H₁.IsHermitian := by
        ext i j
        simp only [H₁, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose, RCLike.star_def, map_div₀, map_one, map_ofNat]
        dsimp; ring
      have hH₁_mem : H₁ ∈ LinearMap.range G.k0Bar :=
        ⟨G.k0Bar ((1 / 2 : ℂ) • (Y + Yᴴ)), by simp [H₁, map_add, map_smul, G.k0Bar_conjTranspose]⟩
      have hH₂_isHerm : H₂.IsHermitian := by
        ext i j
        simp only [H₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose, RCLike.star_def, map_div₀, map_neg, Complex.conj_I,
          map_ofNat]
        dsimp; ring
      have hH₂_mem : H₂ ∈ LinearMap.range G.k0Bar :=
        ⟨G.k0Bar ((-Complex.I / 2 : ℂ) • (Y - Yᴴ)),
          by simp [H₂, map_sub, map_smul, G.k0Bar_conjTranspose]⟩
      have hmem_span : ∀ v : HermSlowVec G, v.val ∈ Submodule.span ℂ (Set.range S) := fun v ↦ by
        have hv_eq : v.val = ∑ d, (b.repr v d : ℂ) • S d := by
          have hsum := congrArg HermSlowVec.val (b.sum_repr v).symm
          rw [val_sum_hermSlowVec] at hsum
          exact hsum.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
        rw [hv_eq]
        exact Submodule.sum_mem _ fun d _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
      have hX_eq : G.k0Bar Y = H₁ + Complex.I • H₂ := by
        ext i j
        simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination
          (norm := ring_nf) ((G.k0Bar Y i j - (G.k0Bar Y)ᴴ i j) / 2) * Complex.I_sq
      rw [hX_eq]
      exact Submodule.add_mem _ (hmem_span ⟨H₁, hH₁_isHerm, hH₁_mem⟩)
        (Submodule.smul_mem _ Complex.I (hmem_span ⟨H₂, hH₂_isHerm, hH₂_mem⟩))
  let v₁ : HermSlowVec G := ⟨G.k0Bar 1, G.isHermitian_k0Bar Matrix.isHermitian_one, ⟨1, rfl⟩⟩
  have hv₁_ne : v₁ ≠ 0 := by
    intro h0
    have htr1 : (G.k0Bar (1 : Matrix G.n G.n ℂ)).trace = 0 := by
      have hv0 : v₁.val = 0 := congrArg HermSlowVec.val h0
      simpa [v₁] using congrArg Matrix.trace hv0
    rw [G.isCPTP_k0Bar.2 1, Matrix.trace_one] at htr1
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero htr1
  have hnt : Nontrivial (HermSlowVec G) := ⟨⟨v₁, 0, hv₁_ne⟩⟩
  let B : HermitianQuasiBasis G := ⟨_, S, hmem, hherm, htr, hspan⟩
  exact ⟨B, Module.finrank_pos⟩

end CanonicalBasisConstruction

/-- Canonical orthonormal Hermitian basis of $\mathcal{D}_0 =
\mathrm{range}(\overline{\mathcal{K}}_0)$ with positive dimension $\bar{d} > 0$. -/
def canonicalBasis : HermitianQuasiBasis G :=
  Classical.choose G.exists_hermitianQuasiBasis_nonempty

theorem canonicalBasis_dBar_pos : 0 < G.canonicalBasis.dBar :=
  Classical.choose_spec G.exists_hermitianQuasiBasis_nonempty

end TwoScaleGKSL

namespace HermitianQuasiBasis

variable {G : TwoScaleGKSL} (B : HermitianQuasiBasis G)

@[simp]
theorem k0Bar_S (d : Fin B.dBar) : G.k0Bar (B.S d) = B.S d :=
  (G.mem_range_k0Bar_iff).mp (B.mem_range d)

@[simp]
theorem l0_S (d : Fin B.dBar) : G.l0 (B.S d) = 0 :=
  (LinearMap.mem_ker).mp (G.range_k0Bar_eq_ker_l0 ▸ B.mem_range d)

theorem norm_S (d : Fin B.dBar) : ‖B.S d‖ = 1 := by
  have hsq : ‖B.S d‖ ^ 2 = 1 := by
    have htr := trace_mul_self_eq_norm_sq_of_isHermitian (B.isHermitian d)
    rw [B.trace_mul d d] at htr
    simp only [↓reduceIte] at htr
    exact Complex.ofReal_injective htr.symm
  nlinarith [norm_nonneg (B.S d)]

/-- Invariant operator $\mathbf{J}_d := \overline{\mathcal{K}}_0^*(\mathbf{S}_d)$ attached to
$\mathbf{S}_d$ (Section 2.2 of `arXiv:2303.17308v2`). -/
@[expose] def J (d : Fin B.dBar) : Matrix G.n G.n ℂ := G.k0BarAdj (B.S d)

theorem J_def (d : Fin B.dBar) : B.J d = G.k0BarAdj (B.S d) := rfl

/-- Each invariant operator $\mathbf{J}_d$ is Hermitian. -/
theorem isHermitian_J (d : Fin B.dBar) : (B.J d).IsHermitian := by
  rw [J_def]
  exact G.isHermitian_k0BarAdj (B.isHermitian d)

/-- Each $\mathbf{J}_d$ is a steady state of the adjoint dynamics:
$\mathcal{L}_0^*(\mathbf{J}_d) = 0$. -/
@[simp]
theorem l0Adj_J (d : Fin B.dBar) : G.l0Adj (B.J d) = 0 := by
  rw [J_def]
  exact G.l0Adj_k0BarAdj (B.S d)

@[simp]
theorem k0BarAdj_J (d : Fin B.dBar) : G.k0BarAdj (B.J d) = B.J d := by
  rw [J_def]
  exact G.k0BarAdj_k0BarAdj (B.S d)

/-- Convergence $\lim_{t \to +\infty} \exp(t\mathcal{L}_0^*)(\mathbf{S}_d) = \mathbf{J}_d$. -/
theorem tendsto_superopExp_l0Adj_S (d : Fin B.dBar) :
    Filter.Tendsto (fun t : ℝ ↦ Matrix.superopExp t G.l0Adj (B.S d))
      Filter.atTop (nhds (B.J d)) := by
  rw [J_def]
  exact G.tendsto_superopExp_l0Adj (B.S d)

/-- Biorthogonality $\mathrm{Tr}(\mathbf{J}_d \mathbf{S}_{d'}) = \delta_{d, d'}$. -/
@[simp]
theorem trace_J_mul_S (d d' : Fin B.dBar) :
    (B.J d * B.S d').trace = if d = d' then 1 else 0 := by
  rw [← (B.isHermitian_J d).eq, J_def, TwoScaleGKSL.k0BarAdj_def,
    trace_conjTranspose_mul_frobeniusAdjoint, (B.isHermitian d).eq, B.k0Bar_S d',
    B.trace_mul d d']

/-- Biorthogonality $\mathrm{Tr}(\mathbf{S}_{d'} \mathbf{J}_d) = \delta_{d, d'}$. -/
@[simp]
theorem trace_S_mul_J (d d' : Fin B.dBar) :
    (B.S d' * B.J d).trace = if d = d' then 1 else 0 := by
  rw [Matrix.trace_mul_comm, B.trace_J_mul_S]

/-- Fundamental adjoint identity $\mathrm{Tr}(\mathbf{S}_d \overline{\mathcal{K}}_0(W)) =
\mathrm{Tr}(\mathbf{J}_d W)$. -/
theorem trace_S_mul_k0Bar (d : Fin B.dBar) (W : Matrix G.n G.n ℂ) :
    (B.S d * G.k0Bar W).trace = (B.J d * W).trace := by
  rw [← (B.isHermitian_J d).eq, J_def, TwoScaleGKSL.k0BarAdj_def,
    trace_conjTranspose_mul_frobeniusAdjoint, (B.isHermitian d).eq]

/-- For any trajectory of $\dot{\rho}_t = \mathcal{L}_0(\rho_t)$, $\mathrm{Tr}(\mathbf{J}_d \rho_t)$
is constant in time. -/
theorem trace_J_superopExp_const (d : Fin B.dBar) (t : ℝ) (ρ₀ : Matrix G.n G.n ℂ) :
    (B.J d * Matrix.superopExp t G.l0 ρ₀).trace = (B.J d * ρ₀).trace := by
  have hfix : Matrix.superopExp t G.l0Adj (B.J d) = B.J d :=
    superopExp_eq_of_eq_zero (B.l0Adj_J d) t
  rw [← (B.isHermitian_J d).eq, ← trace_conjTranspose_mul_frobeniusAdjoint,
    ← superopExp_frobeniusAdjoint, ← TwoScaleGKSL.l0Adj_def, hfix, (B.isHermitian_J d).eq]

/-- Heisenberg spectral decomposition of the asymptotic quantum channel (Eq. `\eqref{eq:cK0}`):
$\overline{\mathcal{K}}_0(\rho_0) =
\sum_{d=1}^{\bar{d}} \mathrm{Tr}(\mathbf{J}_d \rho_0)\mathbf{S}_d$. -/
theorem k0Bar_eq_sum (ρ₀ : Matrix G.n G.n ℂ) :
    G.k0Bar ρ₀ = ∑ d : Fin B.dBar, (B.J d * ρ₀).trace • B.S d := by
  have hmem : G.k0Bar ρ₀ ∈ Submodule.span ℂ (Set.range B.S) := by
    rw [B.span_eq]; exact ⟨ρ₀, rfl⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hsum : (c.sum fun d' a ↦ a • B.S d') = ∑ d : Fin B.dBar, c d • B.S d :=
    Finsupp.sum_fintype _ _ fun _ ↦ zero_smul _ _
  have hc' : ∑ d : Fin B.dBar, c d • B.S d = G.k0Bar ρ₀ := hsum ▸ hc
  refine hc'.symm.trans (Finset.sum_congr rfl fun d _ ↦ ?_)
  congr 1
  have htr : (B.J d * ∑ d' : Fin B.dBar, c d' • B.S d').trace = c d := by
    simp [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]
  rw [← htr, hc', ← (B.isHermitian_J d).eq, J_def, TwoScaleGKSL.k0BarAdj_def,
    trace_conjTranspose_mul_frobeniusAdjoint, trace_conjTranspose_mul_frobeniusAdjoint,
    G.k0Bar_k0Bar, (B.isHermitian d).eq]

/-- Any element $W \in \mathcal{D}_0$ expands in $(\mathbf{S}_d)$ as
$W = \sum_{d=1}^{\bar{d}} \mathrm{Tr}(\mathbf{S}_d W)\mathbf{S}_d$. -/
theorem eq_sum_trace_S_mul_of_mem_range {W : Matrix G.n G.n ℂ}
    (hW : W ∈ LinearMap.range G.k0Bar) :
    W = ∑ d : Fin B.dBar, (B.S d * W).trace • B.S d := by
  have hfix : G.k0Bar W = W := G.mem_range_k0Bar_iff.mp hW
  conv_lhs => rw [← hfix, B.k0Bar_eq_sum W]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← B.trace_S_mul_k0Bar d W, hfix]

/-- Adjoint spectral decomposition
$\overline{\mathcal{K}}_0^*(W) = \sum_{d=1}^{\bar{d}} \mathrm{Tr}(\mathbf{S}_d W)\mathbf{J}_d$. -/
theorem k0BarAdj_eq_sum (W : Matrix G.n G.n ℂ) :
    G.k0BarAdj W = ∑ d : Fin B.dBar, (B.S d * W).trace • B.J d := by
  classical
  ext i j
  have h1 := trace_conjTranspose_mul_frobeniusAdjoint G.k0Bar W (Matrix.single i j (1 : ℂ))
  rw [← TwoScaleGKSL.k0BarAdj_def] at h1
  have h2 : (Wᴴ * G.k0Bar (Matrix.single i j (1 : ℂ))).trace =
      ((∑ d : Fin B.dBar, (B.S d * W).trace • B.J d)ᴴ * Matrix.single i j (1 : ℂ)).trace := by
    rw [B.k0Bar_eq_sum (Matrix.single i j (1 : ℂ))]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, (B.isHermitian_J _).eq,
      Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hstar : star ((B.S d * W).trace) = (Wᴴ * B.S d).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (B.isHermitian d).eq]
    rw [hstar, Matrix.trace_mul_comm (Wᴴ) (B.S d)]
    ring
  have heq : (((G.k0BarAdj W - ∑ d : Fin B.dBar, (B.S d * W).trace • B.J d)ᴴ) *
      Matrix.single i j (1 : ℂ)).trace = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, h1, h2, sub_self]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
    mul_ite, mul_one, mul_zero, Matrix.conjTranspose_apply] at heq
  rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx.symm]) (by simp),
    Finset.sum_eq_single i (fun y _ hy ↦ by simp [hy.symm]) (by simp)] at heq
  simp only at heq
  exact sub_eq_zero.mp (star_eq_zero.mp heq)

/-- Asymptotic convergence formula (Eq. `\eqref{eq:cK0}`):
$\lim_{t \to +\infty} \exp(t\mathcal{L}_0)(\rho_0) =
\sum_{d=1}^{\bar{d}} \mathrm{Tr}(\mathbf{J}_d \rho_0) \mathbf{S}_d$. -/
theorem tendsto_superopExp_eq_sum (ρ₀ : Matrix G.n G.n ℂ) :
    Filter.Tendsto (fun t : ℝ ↦ Matrix.superopExp t G.l0 ρ₀)
      Filter.atTop (nhds (∑ d : Fin B.dBar, (B.J d * ρ₀).trace • B.S d)) := by
  rw [← B.k0Bar_eq_sum ρ₀]
  exact G.tendsto_superopExp_l0 ρ₀

/-- Linear independence of the basis $(\mathbf{S}_d)_{d=1}^{\bar{d}}$. -/
theorem linearIndependent_S : LinearIndependent ℂ B.S := by
  rw [linearIndependent_iff']
  intro s c hc d hd
  have htr : (B.J d * ∑ d' ∈ s, c d' • B.S d').trace = 0 := by
    rw [hc, Matrix.mul_zero, Matrix.trace_zero]
  simpa [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, hd] using htr

/-- Dimension $\dim_{\mathbb{C}} \mathcal{D}_0 = \bar{d}$. -/
theorem finrank_range_k0Bar : Module.finrank ℂ (LinearMap.range G.k0Bar) = B.dBar := by
  let b : Module.Basis (Fin B.dBar) ℂ (LinearMap.range G.k0Bar) :=
    Module.Basis.mk
      (v := fun d ↦ ⟨B.S d, B.mem_range d⟩)
      (by
        have h := B.linearIndependent_S
        refine h.of_comp (LinearMap.range G.k0Bar).subtype)
      (by
        rintro ⟨x, hx⟩ -
        have hx' : x ∈ Submodule.span ℂ (Set.range B.S) := B.span_eq.symm ▸ hx
        obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx'
        have hmem_span : ∀ d : Fin B.dBar, (⟨B.S d, B.mem_range d⟩ : LinearMap.range G.k0Bar) ∈
            Submodule.span ℂ (Set.range fun d : Fin B.dBar ↦
              (⟨B.S d, B.mem_range d⟩ : LinearMap.range G.k0Bar)) :=
          fun d ↦ Submodule.subset_span ⟨d, rfl⟩
        have hsum : (⟨c.sum fun d a ↦ a • B.S d, hx⟩ : LinearMap.range G.k0Bar) =
            c.sum fun d a ↦ a • (⟨B.S d, B.mem_range d⟩ : LinearMap.range G.k0Bar) := by
          ext i j; simp [Finsupp.sum]
        rw [hsum]
        exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (hmem_span d))
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- The unperturbed fast invariant subspace
$\mathcal{F}_0 := \{ \rho \mid \forall d \in \{1, \ldots, \bar{d}\},\,
\mathrm{Tr}(\mathbf{J}_d \rho) = 0 \}$. -/
@[expose] def fastSubspace0 : Submodule ℂ (Matrix G.n G.n ℂ) where
  carrier := {ρ : Matrix G.n G.n ℂ | ∀ d : Fin B.dBar, (B.J d * ρ).trace = 0}
  zero_mem' d := by simp
  add_mem' ha hb d := by rw [Matrix.mul_add, Matrix.trace_add, ha d, hb d, add_zero]
  smul_mem' c ρ hρ d := by rw [Matrix.mul_smul, Matrix.trace_smul, hρ d, smul_zero]

@[simp]
theorem mem_fastSubspace0 {ρ : Matrix G.n G.n ℂ} :
    ρ ∈ B.fastSubspace0 ↔ ∀ d : Fin B.dBar, (B.J d * ρ).trace = 0 := Iff.rfl

/-- $\mathcal{F}_0$ coincides with $\ker(\overline{\mathcal{K}}_0)$. -/
theorem fastSubspace0_eq_ker_k0Bar : B.fastSubspace0 = LinearMap.ker G.k0Bar := by
  ext ρ
  rw [mem_fastSubspace0, LinearMap.mem_ker, B.k0Bar_eq_sum]
  refine ⟨fun h ↦ Finset.sum_eq_zero fun d _ ↦ by simp [h d], fun h d ↦ ?_⟩
  have htr : (B.J d * ∑ d' : Fin B.dBar, (B.J d' * ρ).trace • B.S d').trace = 0 := by
    rw [h, Matrix.mul_zero, Matrix.trace_zero]
  simpa [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul] using htr

/-- $\mathcal{F}_0$ coincides with the set of trajectories exponentially converging to $0$ under
$\exp(t\mathcal{L}_0)$. -/
theorem mem_fastSubspace0_iff_tendsto_zero {ρ : Matrix G.n G.n ℂ} :
    ρ ∈ B.fastSubspace0 ↔
      Filter.Tendsto (fun t : ℝ ↦ Matrix.superopExp t G.l0 ρ) Filter.atTop (nhds 0) := by
  rw [B.fastSubspace0_eq_ker_k0Bar, LinearMap.mem_ker]
  refine ⟨fun h ↦ h ▸ G.tendsto_superopExp_l0 ρ, fun h ↦ ?_⟩
  exact tendsto_nhds_unique (G.tendsto_superopExp_l0 ρ) h

/-- Exponential decay bound on $\mathcal{F}_0$: $\|\exp(t\mathcal{L}_0)(\rho)\|_F \le
M_0 \mathrm{e}^{-\gamma_0 t} \|\rho\|_F$ for all $\rho \in \mathcal{F}_0$ and $t \ge 0$. -/
theorem norm_superopExp_le_of_mem_fastSubspace0 {ρ : Matrix G.n G.n ℂ}
    (hρ : ρ ∈ B.fastSubspace0) {t : ℝ} (ht : 0 ≤ t) :
    ‖Matrix.superopExp t G.l0 ρ‖ ≤ G.M₀ * Real.exp (-G.γ₀ * t) * ‖ρ‖ := by
  have hk0 : G.k0Bar ρ = 0 := (LinearMap.mem_ker).mp (B.fastSubspace0_eq_ker_k0Bar ▸ hρ)
  have hconv : ‖Matrix.superopExp t G.l0 ρ - G.k0Bar ρ‖ ≤ G.M₀ * Real.exp (-G.γ₀ * t) * ‖ρ‖ := by
    rw [TwoScaleGKSL.l0_def]
    exact G.exp_conv t ht ρ
  simpa [hk0] using hconv

/-- For any real coordinate vector $c : \mathrm{Fin}\;\bar{d} \to \mathbb{R}$,
$\sum_d c_d \mathbf{S}_d$ is Hermitian. -/
theorem isHermitian_sum_real_smul_S (c : Fin B.dBar → ℝ) :
    (∑ d : Fin B.dBar, (c d : ℂ) • B.S d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, (B.isHermitian d).eq]

/-- For any real coordinate vector $c : \mathrm{Fin}\;\bar{d} \to \mathbb{R}$, the squared
Frobenius norm of $\sum_d c_d \mathbf{S}_d$ equals $\sum_d c_d^2$. -/
theorem norm_sum_real_smul_S_sq (c : Fin B.dBar → ℝ) :
    ‖∑ d : Fin B.dBar, (c d : ℂ) • B.S d‖ ^ 2 = ∑ d : Fin B.dBar, c d ^ 2 := by
  set X := ∑ d : Fin B.dBar, (c d : ℂ) • B.S d
  have hX : X.IsHermitian := B.isHermitian_sum_real_smul_S c
  have htr : (X * X).trace = ((∑ d : Fin B.dBar, c d ^ 2 : ℝ) : ℂ) := by
    simp only [X, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, B.trace_mul, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  rw [trace_mul_self_eq_norm_sq_of_isHermitian hX] at htr
  exact Complex.ofReal_injective htr

/-- Isometry between Euclidean coordinates on $\mathbb{R}^{\bar{d}}$ and the Frobenius norm on
$\mathrm{span}_{\mathbb{R}}\{\mathbf{S}_d\}$:
$\bigl\|\sum_d c_d \mathbf{S}_d\bigr\|_F = \|c\|_2$. -/
theorem norm_sum_real_smul_S_eq (c : Fin B.dBar → ℝ) :
    ‖∑ d : Fin B.dBar, (c d : ℂ) • B.S d‖ = ‖WithLp.toLp 2 c‖ := by
  have hsq : ‖∑ d : Fin B.dBar, (c d : ℂ) • B.S d‖ ^ 2 = ‖WithLp.toLp 2 c‖ ^ 2 := by
    rw [B.norm_sum_real_smul_S_sq, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (∑ d : Fin B.dBar, (c d : ℂ) • B.S d), norm_nonneg (WithLp.toLp 2 c)]

theorem norm_trace_J_mul_le (d : Fin B.dBar) (W : Matrix G.n G.n ℂ) :
    ‖(B.J d * W).trace‖ ≤ ‖B.J d‖ * ‖W‖ := by
  have h := norm_trace_conjTranspose_mul_le (B.J d) W
  rwa [(B.isHermitian_J d).eq] at h

theorem norm_trace_S_mul_le (d : Fin B.dBar) (W : Matrix G.n G.n ℂ) :
    ‖(B.S d * W).trace‖ ≤ ‖W‖ := by
  have h := norm_trace_conjTranspose_mul_le (B.S d) W
  rwa [(B.isHermitian d).eq, B.norm_S d, one_mul] at h

end HermitianQuasiBasis

end Papers.arxiv_2303_17308
