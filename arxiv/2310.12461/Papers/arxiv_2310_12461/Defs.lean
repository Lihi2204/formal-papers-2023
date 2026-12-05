module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngkyu Lee, Jongho Park, Chang-Ock Lee,
   "Balanced Group Convolution: An Improved Group Convolution Based on Approximability
   Estimates", arXiv:2310.12461 (v1), https://arxiv.org/abs/2310.12461v1, DOI:
   https://doi.org/10.1007/s10044-025-01542-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Channel Spaces, Group Convolution, and Balanced Group Convolution

Formalizes the channel spaces, single-channel convolution stencils, standard multi-channel
convolution (`\eqref{eqn:full}`, `\eqref{eqn:full_group}`), group convolution
(`\eqref{eqn:group}`), intergroup mean, and balanced group convolution (`\eqref{eqn:balanced}`)
from Section 2 and Section 3.1 of Lee, Park, and Lee (`arXiv:2310.12461v1`).

## Main declarations

- `ChannelVec`: single-channel Euclidean space `EuclideanSpace ℝ (Fin D)`.
- `MultiChannelVec`: `n`-channel Euclidean space `PiLp 2 (fun _ : Fin n ↦ ChannelVec D)`.
- `ConvKernelSpec`: single-channel linear convolution architecture with `K` kernel parameters
  satisfying the single-occurrence column norm bound `\eqref{lem1:Young}`.
- `ConvKernelSpec.ofTap` and `ConvKernelSpec.circulant1D`: concrete stencil constructors.
- `StdConvWeights` and `stdConvApply`: standard convolution weights and operator
  (`\eqref{eqn:full}`).
- `groupSlice`, `groupMerge`, `groupBlock`, and `intergroupMean`: even `N`-group channel
  partition and intergroup mean `\bar{\mathbf{x}}`.
- `GroupConvWeights` and `groupConvApply`: group convolution (`\eqref{eqn:group}`).
- `BalancedGroupConvWeights` and `balancedGroupConvApply`: balanced group convolution
  (`\eqref{eqn:balanced}`).

## Source correspondence

- `elsarticle-template-harv.tex` (`\label{Sec:GC}`,
  `\eqref{eqn:full}`, `\eqref{eqn:full_group}`, `\eqref{eqn:group}`, `\eqref{eqn:balanced}`).
-/

namespace Papers.arxiv_2310_12461

open scoped BigOperators

@[expose] public section

/-- A single channel of spatial dimension `D`, equipped with the Euclidean `ℓ²`-norm. -/
abbrev ChannelVec (D : ℕ) : Type :=
  EuclideanSpace ℝ (Fin D)

/-- An `n`-channel tensor `x = (x_1, …, x_n)` with `x_j ∈ ℝ^D`, equipped with the
channel-summed Euclidean `ℓ²`-norm `‖x‖² = ∑ j, ‖x.ofLp j‖²`. -/
abbrev MultiChannelVec (n D : ℕ) : Type :=
  PiLp 2 (fun _ : Fin n ↦ ChannelVec D)

/-- Parameter tensor `W = [W_{ij}]` of a standard convolution mapping `n` input channels to `m`
output channels, where each single-channel filter has `K` parameters. -/
abbrev StdConvWeights (m n K : ℕ) : Type :=
  Fin m → Fin n → EuclideanSpace ℝ (Fin K)

/-- Parameters `W_{gp} = \mathrm{diag}(W^{11}, …, W^{NN})` of a group convolution with
`N` groups of `n_N` input channels and `m_N` output channels each. -/
abbrev GroupConvWeights (N mN nN K : ℕ) : Type :=
  Fin N → StdConvWeights mN nN K

end

public section

/-- A single-channel-to-single-channel linear convolution architecture on `ℝ^D` parameterized by
`K` kernel weights, where each parameter `w_k` multiplies each input entry `x_d` at most once
in the output formula `W(w) x = X(x) w`. -/
structure ConvKernelSpec (D K : ℕ) where
  /-- Linear map sending a `K`-dimensional kernel parameter vector `w` to the single-channel
  linear convolution operator `ChannelVec D →ₗ[ℝ] ChannelVec D`. -/
  op : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] (ChannelVec D →ₗ[ℝ] ChannelVec D)
  /-- Single-occurrence column norm bound (`\eqref{lem1:Young}`): for every input `x` and
  kernel index `k`, the `k`-th column `d ↦ (op (e_k) x).ofLp d` of the parameter-action matrix
  `X(x)` has `ℓ²`-norm at most `‖x‖`. -/
  col_norm_le : ∀ (x : ChannelVec D) (k : Fin K),
    ‖(WithLp.toLp 2 (fun d : Fin D ↦ (op (EuclideanSpace.single k 1) x).ofLp d) :
      ChannelVec D)‖ ≤ ‖x‖

/-- The `D × K` parameter-action matrix `X(x)` of a single-channel convolution specification
`spec` on input `x : ChannelVec D`, satisfying `spec.op w x = X(x) w`. -/
noncomputable def paramMatrix {D K : ℕ} (spec : ConvKernelSpec D K) (x : ChannelVec D) :
    Matrix (Fin D) (Fin K) ℝ :=
  Matrix.of fun d k ↦ (spec.op (EuclideanSpace.single k 1) x).ofLp d

@[simp]
theorem paramMatrix_apply {D K : ℕ} (spec : ConvKernelSpec D K) (x : ChannelVec D)
    (d : Fin D) (k : Fin K) :
    paramMatrix spec x d k = (spec.op (EuclideanSpace.single k 1) x).ofLp d := by
  unfold paramMatrix
  rfl

/-- Expansion of `spec.op w x` in terms of the parameter-action matrix `paramMatrix spec x`
(`W x = X w` in `\eqref{lem:Young}`). -/
theorem convKernelSpec_op_apply {D K : ℕ} (spec : ConvKernelSpec D K)
    (w : EuclideanSpace ℝ (Fin K)) (x : ChannelVec D) (d : Fin D) :
    (spec.op w x).ofLp d = ∑ k : Fin K, paramMatrix spec x d k * w.ofLp k := by
  have hw : w = ∑ k : Fin K, w.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm,
    paramMatrix_apply]

/-- Construct a `ConvKernelSpec` from any spatial index tap map
`tap : Fin D → Fin K → Option (Fin D)` that is injective in the output coordinate `d` for each
kernel index `k`. -/
def ConvKernelSpec.ofTap {D K : ℕ} (tap : Fin D → Fin K → Option (Fin D))
    (hinj : ∀ k : Fin K, Set.InjOn (fun d : Fin D ↦ tap d k) {d | (tap d k).isSome}) :
    ConvKernelSpec D K where
  op :=
    { toFun := fun w ↦
        { toFun := fun x ↦
            WithLp.toLp 2 fun d : Fin D ↦
              ∑ k : Fin K, w.ofLp k * match tap d k with | some d' => x.ofLp d' | none => 0
          map_add' := fun x y ↦ by
            ext d
            simp only [PiLp.add_apply]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            cases tap d k <;> simp [mul_add]
          map_smul' := fun c x ↦ by
            ext d
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            cases tap d k <;> simp [mul_left_comm] }
      map_add' := fun w₁ w₂ ↦ by
        ext x d
        simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, LinearMap.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        cases tap d k <;> simp [add_mul]
      map_smul' := fun c w ↦ by
        ext x d
        simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        cases tap d k <;> simp [mul_assoc] }
  col_norm_le := fun x k ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    let v : ChannelVec D := WithLp.toLp 2 fun d : Fin D ↦
      match tap d k with | some j => x.ofLp j | none => 0
    have hv_eq : (WithLp.toLp 2 (fun d : Fin D ↦
        ∑ k' : Fin K, (EuclideanSpace.single k (1 : ℝ)).ofLp k' *
          match tap d k' with | some j => x.ofLp j | none => 0) : ChannelVec D) = v := by
      ext d
      simp [v, EuclideanSpace.single]
    rw [hv_eq]
    have hsq : ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ d : Fin D,
          ‖v.ofLp d‖ ^ 2 = match tap d k with | some j => ‖x.ofLp j‖ ^ 2 | none => 0 := by
        intro d
        simp only [v]
        cases tap d k <;> simp
      simp_rw [hterm]
      let S : Finset (Fin D) := Finset.univ.filter fun d ↦ (tap d k).isSome
      have hsumS : (∑ d : Fin D, match tap d k with | some j => ‖x.ofLp j‖ ^ 2 | none => 0) =
          ∑ d ∈ S, match tap d k with | some j => ‖x.ofLp j‖ ^ 2 | none => 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d ↦ (tap d k).isSome)]
        suffices hzero : (∑ d ∈ Finset.univ.filter (fun d ↦ ¬(tap d k).isSome),
            match tap d k with | some j => ‖x.ofLp j‖ ^ 2 | none => 0) = 0 by
          simp only [S, hzero, add_zero]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
          Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hd
        rw [hd]
      rw [hsumS]
      have himg : (∑ d ∈ S, match tap d k with | some j => ‖x.ofLp j‖ ^ 2 | none => 0) =
          ∑ j ∈ S.biUnion (fun d ↦ (tap d k).toFinset), ‖x.ofLp j‖ ^ 2 := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun d hd ↦ ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
            Option.isSome_iff_exists] at hd
          rcases hd with ⟨j, hj⟩
          simp [hj]
        · intro d₁ hd₁ d₂ hd₂ hne
          simp only [S, Finset.coe_filter, Finset.mem_univ, true_and] at hd₁ hd₂
          change Disjoint (tap d₁ k).toFinset (tap d₂ k).toFinset
          rw [Finset.disjoint_left]
          intro j hj₁ hj₂
          simp only [Option.mem_toFinset] at hj₁ hj₂
          exact hne (hinj k hd₁ hd₂ (hj₁.trans hj₂.symm))
      rw [himg]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _
    nlinarith [norm_nonneg v, norm_nonneg x]

/-- Concrete 1D circular convolution stencil `(W(w) x)_d = ∑ k, w_k x_{(d + k) mod D}` on
`ChannelVec D` with `K` kernel parameters (`0 < D`). -/
def ConvKernelSpec.circulant1D (D K : ℕ) [NeZero D] : ConvKernelSpec D K :=
  ConvKernelSpec.ofTap
    (fun d k ↦ some ⟨(d.val + k.val) % D, Nat.mod_lt _ (NeZero.pos D)⟩)
    (fun k d₁ _ d₂ _ h ↦ by
      have hmod : (d₁.val + k.val) % D = (d₂.val + k.val) % D :=
        congrArg Fin.val (Option.some.inj h)
      have h1 : d₁.val % D = d₂.val % D :=
        Nat.ModEq.add_right_cancel' k.val hmod
      rw [Nat.mod_eq_of_lt d₁.isLt, Nat.mod_eq_of_lt d₂.isLt] at h1
      exact Fin.ext h1)

/-- Squared parameter `ℓ²`-norm `‖W‖_{par}² = ∑_{i,j} ‖W_{ij}‖²` of a standard convolution. -/
noncomputable def paramNormSq {m n K : ℕ} (W : StdConvWeights m n K) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ‖W i j‖ ^ 2

theorem paramNormSq_def {m n K : ℕ} (W : StdConvWeights m n K) :
    paramNormSq W = ∑ i : Fin m, ∑ j : Fin n, ‖W i j‖ ^ 2 := by
  unfold paramNormSq
  rfl

theorem paramNormSq_nonneg {m n K : ℕ} (W : StdConvWeights m n K) :
    0 ≤ paramNormSq W := by
  unfold paramNormSq
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Standard convolutional layer `W x` (`\eqref{eqn:full}`): `(W x)_i = ∑_{j=1}^n W_{ij} x_j`. -/
def stdConvApply {D K m n : ℕ} (spec : ConvKernelSpec D K)
    (W : StdConvWeights m n K) (x : MultiChannelVec n D) : MultiChannelVec m D :=
  WithLp.toLp 2 fun i : Fin m ↦ ∑ j : Fin n, spec.op (W i j) (x.ofLp j)

@[simp]
theorem stdConvApply_apply {D K m n : ℕ} (spec : ConvKernelSpec D K)
    (W : StdConvWeights m n K) (x : MultiChannelVec n D) (i : Fin m) :
    (stdConvApply spec W x).ofLp i = ∑ j : Fin n, spec.op (W i j) (x.ofLp j) := by
  unfold stdConvApply
  rfl

/-- Extract the `k`-th group `x^k = (x_{(k-1)n_N + 1}, …, x_{k n_N})` of an `(N * n_N)`-channel
vector (`\cref{Sec:GC}`). -/
def groupSlice {N nN D : ℕ} (k : Fin N) (x : MultiChannelVec (N * nN) D) :
    MultiChannelVec nN D :=
  WithLp.toLp 2 fun r : Fin nN ↦ x.ofLp (finProdFinEquiv (k, r))

@[simp]
theorem groupSlice_apply {N nN D : ℕ} (k : Fin N) (x : MultiChannelVec (N * nN) D) (r : Fin nN) :
    (groupSlice k x).ofLp r = x.ofLp (finProdFinEquiv (k, r)) := by
  unfold groupSlice
  rfl

/-- Assemble `N` group vectors `g^1, …, g^N` of `m_N` channels each into a single
`(N * m_N)`-channel vector. -/
def groupMerge {N mN D : ℕ} (g : Fin N → MultiChannelVec mN D) :
    MultiChannelVec (N * mN) D :=
  WithLp.toLp 2 fun idx : Fin (N * mN) ↦
    let p := finProdFinEquiv.symm idx
    (g p.1).ofLp p.2

@[simp]
theorem groupMerge_apply {N mN D : ℕ} (g : Fin N → MultiChannelVec mN D) (idx : Fin (N * mN)) :
    (groupMerge g).ofLp idx =
      (g (finProdFinEquiv.symm idx).1).ofLp (finProdFinEquiv.symm idx).2 := by
  unfold groupMerge
  rfl

@[simp]
theorem groupSlice_groupMerge {N mN D : ℕ} (g : Fin N → MultiChannelVec mN D) (k : Fin N) :
    groupSlice k (groupMerge g) = g k := by
  ext r
  simp

@[simp]
theorem groupMerge_groupSlice {N nN D : ℕ} (x : MultiChannelVec (N * nN) D) :
    groupMerge (fun k ↦ groupSlice k x) = x := by
  ext idx
  simp only [groupMerge_apply, groupSlice_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Squared `ℓ²`-norm decomposes across the `N` channel groups: `‖x‖² = ∑_{k=1}^N ‖x^k‖²`. -/
theorem norm_sq_eq_sum_groups {N nN D : ℕ} (x : MultiChannelVec (N * nN) D) :
    ‖x‖ ^ 2 = ∑ k : Fin N, ‖groupSlice k x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hslice : ∀ k : Fin N,
      ‖groupSlice k x‖ ^ 2 = ∑ r : Fin nN, ‖x.ofLp (finProdFinEquiv (k, r))‖ ^ 2 := by
    intro k
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [groupSlice_apply]
  simp_rw [hslice]
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv (fun idx : Fin (N * nN) ↦ ‖x.ofLp idx‖ ^ 2)).symm

/-- Extract the `(k, l)`-th group block `W^{kl}` of size `m_N × n_N` from a standard convolution
`W` of size `(N * m_N) × (N * n_N)` (`\eqref{eqn:full_group}`). -/
def groupBlock {N mN nN K : ℕ} (W : StdConvWeights (N * mN) (N * nN) K) (k l : Fin N) :
    StdConvWeights mN nN K :=
  fun r s ↦ W (finProdFinEquiv (k, r)) (finProdFinEquiv (l, s))

@[simp]
theorem groupBlock_apply {N mN nN K : ℕ} (W : StdConvWeights (N * mN) (N * nN) K)
    (k l : Fin N) (r : Fin mN) (s : Fin nN) :
    groupBlock W k l r s = W (finProdFinEquiv (k, r)) (finProdFinEquiv (l, s)) := by
  unfold groupBlock
  rfl

/-- Squared parameter norm decomposes across the `N × N` group blocks:
`‖W‖_{par}² = ∑_{k=1}^N ∑_{l=1}^N ‖W^{kl}‖_{par}²`. -/
theorem paramNormSq_eq_sum_blocks {N mN nN K : ℕ} (W : StdConvWeights (N * mN) (N * nN) K) :
    paramNormSq W = ∑ k : Fin N, ∑ l : Fin N, paramNormSq (groupBlock W k l) := by
  unfold paramNormSq
  simp_rw [groupBlock_apply]
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun i : Fin (N * mN) ↦ ∑ j : Fin (N * nN), ‖W i j‖ ^ 2)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∀ r : Fin mN,
      (∑ j : Fin (N * nN), ‖W (finProdFinEquiv (k, r)) j‖ ^ 2) =
      ∑ l : Fin N, ∑ s : Fin nN, ‖W (finProdFinEquiv (k, r)) (finProdFinEquiv (l, s))‖ ^ 2 := by
    intro r
    rw [← Equiv.sum_comp finProdFinEquiv
      (fun j : Fin (N * nN) ↦ ‖W (finProdFinEquiv (k, r)) j‖ ^ 2), Fintype.sum_prod_type]
  simp_rw [hinner]
  rw [Finset.sum_comm]

/-- Block-matrix action of a standard convolution (`\eqref{eqn:full_group}`):
`(W x)^k = ∑_{l=1}^N W^{kl} x^l`. -/
theorem stdConvApply_groupSlice {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (W : StdConvWeights (N * mN) (N * nN) K) (x : MultiChannelVec (N * nN) D) (k : Fin N) :
    groupSlice k (stdConvApply spec W x) =
      ∑ l : Fin N, stdConvApply spec (groupBlock W k l) (groupSlice l x) := by
  ext r d
  simp only [groupSlice_apply, stdConvApply_apply, WithLp.ofLp_sum, Finset.sum_apply,
    groupBlock_apply]
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun j : Fin (N * nN) ↦ (spec.op (W (finProdFinEquiv (k, r)) j) (x.ofLp j)).ofLp d),
    Fintype.sum_prod_type]

/-- Intergroup mean `\bar{\mathbf{x}} = \frac{1}{N} \sum_{k=1}^N \mathbf{x}^k`
(`\cref{Sec:Main}.1`). -/
noncomputable def intergroupMean {N nN D : ℕ} (x : MultiChannelVec (N * nN) D) :
    MultiChannelVec nN D :=
  ((N : ℝ)⁻¹) • ∑ k : Fin N, groupSlice k x

theorem intergroupMean_def {N nN D : ℕ} (x : MultiChannelVec (N * nN) D) :
    intergroupMean x = ((N : ℝ)⁻¹) • ∑ k : Fin N, groupSlice k x := by
  unfold intergroupMean
  rfl

/-- Group convolution operator `W_{gp} x` (`\eqref{eqn:group}`): `(W_{gp} x)^k = W_{gp}^k x^k`. -/
def groupConvApply {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (Wgp : GroupConvWeights N mN nN K) (x : MultiChannelVec (N * nN) D) :
    MultiChannelVec (N * mN) D :=
  groupMerge fun k : Fin N ↦ stdConvApply spec (Wgp k) (groupSlice k x)

@[simp]
theorem groupConvApply_groupSlice {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (Wgp : GroupConvWeights N mN nN K) (x : MultiChannelVec (N * nN) D) (k : Fin N) :
    groupSlice k (groupConvApply spec Wgp x) = stdConvApply spec (Wgp k) (groupSlice k x) := by
  simp [groupConvApply]

/-- Parameters of a balanced group convolution (`\eqref{eqn:balanced}`): block-diagonal filters
`diag^k` (`k = 1, …, N`) together with intergroup-mean filters `\bar{W}^k` (`k = 1, …, N`). -/
@[ext]
structure BalancedGroupConvWeights (N mN nN K : ℕ) where
  /-- Diagonal group filters `W^{kk}` operating on `x^k`. -/
  diag : Fin N → StdConvWeights mN nN K
  /-- Balancing filters `\bar{W}^k` operating on the intergroup mean `\bar{x}`. -/
  bal : Fin N → StdConvWeights mN nN K

/-- Balanced group convolution operator `W_{bal} x` (`\eqref{eqn:balanced}`):
`(W_{bal} x)^k = W_{bal,diag}^k x^k + \bar{W}^k \bar{x}`. -/
noncomputable def balancedGroupConvApply {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (Wbal : BalancedGroupConvWeights N mN nN K) (x : MultiChannelVec (N * nN) D) :
    MultiChannelVec (N * mN) D :=
  groupMerge fun k : Fin N ↦
    stdConvApply spec (Wbal.diag k) (groupSlice k x) +
      stdConvApply spec (Wbal.bal k) (intergroupMean x)

@[simp]
theorem balancedGroupConvApply_groupSlice {D K N mN nN : ℕ} (spec : ConvKernelSpec D K)
    (Wbal : BalancedGroupConvWeights N mN nN K) (x : MultiChannelVec (N * nN) D) (k : Fin N) :
    groupSlice k (balancedGroupConvApply spec Wbal x) =
      stdConvApply spec (Wbal.diag k) (groupSlice k x) +
        stdConvApply spec (Wbal.bal k) (intergroupMean x) := by
  simp [balancedGroupConvApply]

end

end Papers.arxiv_2310_12461
