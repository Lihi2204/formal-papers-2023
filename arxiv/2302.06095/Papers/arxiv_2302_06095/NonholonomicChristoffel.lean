module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. N. Storchak, "On the geometric
   representation of the path integral reduction Jacobian in the path integral for interacting
   systems: The case of dependent coordinates in the description of reduced motion on the orbit
   space", arXiv:2302.06095 (v2), https://arxiv.org/abs/2302.06095. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06095.KillingAndSigma
public import Papers.arxiv_2302_06095.HorizontalLift

/-!
# Nonholonomic Christoffel Symbols, Koszul Verification, Traces, and Regularity

Defines the nonholonomic Christoffel symbols $\check\Gamma^{\mathscr D}_{\mathscr A \mathscr B}$
of the horizontal-lift frame $(H_A, H_p, L_\alpha)$ for `arXiv:2302.06095v2`, verifies all 27
coordinate-block formulas, proves the full Koszul equation (`checkGamma_koszul`) together with the
block and mixed-table equations, derives trace and unimodular divergence identities, and
establishes coordinate, group, and joint regularity under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v2`): Section 3.1 (lines 602–1030).

## Formalization notes

- `main.tex` line 648 has a typo $H_B \tilde G^{\mathrm H}_{AC}$ for
  $H_b \tilde G^{\mathrm H}_{AC}$ (corrected by the paper itself at line 655).
- `main.tex` line 860 duplicates $\check\Gamma^D_{aB}$ in place of $\check\Gamma^p_{aB}$
  (corrected at line 996).
- `main.tex` line 883 (mixed-table item 2) swaps `a` and `A` on the left-hand side of the
  $(A, \mu, b)$ Koszul equation; `checkGamma_koszul_mixed2` formalizes the intended equation.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold Matrix
open Filter Matrix Topology

section NonholonomicChristoffel

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nP nV nG : ℕ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### Private algebraic and calculus helpers -/

private lemma sum_comm_2_1 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma sum_comm_2_2 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
  (sum_comm_2_1 fun a b c ↦ ∑ d, f a b c d).trans (Finset.sum_congr rfl fun _ _ ↦ sum_comm_2_1 _)

private lemma sum_comm_4_231 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ d, ∑ b, ∑ c, ∑ a, f a b c d :=
  ((Finset.sum_congr rfl fun _ _ ↦ sum_comm_2_1 _).trans Finset.sum_comm).trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))

private lemma sum_symm_mul_antisymm_eq_zero {ι : Type*} [Fintype ι] {M F : ι → ι → ℝ}
    (hM : ∀ i j, M i j = M j i) (hF : ∀ i j, F i j = -F j i) : ∑ i, ∑ j, M i j * F i j = 0 := by
  have h : (∑ i, ∑ j, M i j * F i j) = -∑ i, ∑ j, M i j * F i j := by
    calc _ = ∑ j, ∑ i, M i j * F i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -(M j i * F j i) := Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun i _ ↦ by rw [hM i j, hF i j]; ring
      _ = -∑ j, ∑ i, M j i * F j i := by simp only [Finset.sum_neg_distrib]
  linarith

omit [FiniteDimensional ℝ E_G] [Group G] [LieGroup I_G ∞ G] in
private lemma mdiffAt_sum {ι : Type*} (s : Finset ι) {f : ι → G → ℝ} {a : G}
    (hf : ∀ i ∈ s, MDifferentiableAt I_G 𝓘(ℝ) (f i) a) :
    MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ ∑ i ∈ s, f i b) a :=
  (show (fun b ↦ ∑ i ∈ s, f i b) = ∑ i ∈ s, f i from
    funext fun _ ↦ (Finset.sum_apply ..).symm) ▸ MDifferentiableAt.sum hf

private lemma sum_horizMetricInv_mul_horizMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (A C : Idx nP nV) :
    ∑ B, horizMetricInv S x A B * horizMetric S x B C = projN S x A C := by
  simpa [Matrix.mul_apply] using congrFun (congrFun (horizMetricInv_mul_horizMetric S hx) A) C

private lemma sum_projN_mul_horizDeriv (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (C : Idx nP nV) (f : CoordSpace nP nV → G → ℝ) (a : G) :
    ∑ B, projN S x B C * horizDeriv S B f x a = horizDeriv S C f x a := by
  simp_rw [horizDeriv_def, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hN : ∑ B, projN S x B C * projN S x T B = projN S x T C := by
    simpa [Matrix.mul_apply, mul_comm] using congrFun (congrFun (projN_mul_projN S hx) T) C
  rw [← hN, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma horizDeriv_congr_coord (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (A : Idx nP nV) {f g : CoordSpace nP nV → G → ℝ}
    (hfg : ∀ y ∈ fullDomain S, ∀ b, f y b = g y b) (a : G) :
    horizDeriv S A f x a = horizDeriv S A g x a := by
  simp_rw [horizDeriv_def]; refine Finset.sum_congr rfl fun T _ ↦ congrArg (projN S x T A * ·) ?_
  have hp : pderiv T (fun y ↦ f y a) x = pderiv T (fun y ↦ g y a) x :=
    pderiv_congr_of_eventuallyEq T
      (by filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy; exact hfg y hy a)
  simp_rw [leftField_def, show (fun b ↦ f x b) = fun b ↦ g x b from funext (hfg x hx), hp]

private lemma sum_adMatrix_mul_twistedMetricInv_mul_adMatrix
    (e : Module.Basis (Fin nG) ℝ (GroupLieAlgebra I_G G)) (dInv : Matrix (Fin nG) (Fin nG) ℝ)
    (a : G) (α' β' : Fin nG) :
    ∑ α, ∑ β, adMatrix e a α' α * twistedMetricInv e dInv a α β * adMatrix e a β' β =
      dInv α' β' := by
  have hmat : adMatrix e a * twistedMetricInv e dInv a * (adMatrix e a)ᵀ = dInv := by
    rw [twistedMetricInv_def]
    have ha : adMatrix e a * (adMatrixInv e a * dInv * (adMatrixInv e a)ᵀ) * (adMatrix e a)ᵀ =
        (adMatrix e a * adMatrixInv e a) * dInv * ((adMatrixInv e a)ᵀ * (adMatrix e a)ᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [ha, adMatrix_mul_adMatrixInv, Matrix.one_mul, ← Matrix.transpose_mul,
      adMatrix_mul_adMatrixInv, Matrix.transpose_one, Matrix.mul_one]
  have h := congr_fun (congr_fun hmat α') β'
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at h
  exact Finset.sum_comm.trans h

private lemma sum_twistedMetricInv_mul_twistedMetric_at (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (ν γ : Fin nG) :
    ∑ ε, twistedMetricInv S.basis (orbitMetricInv S x) a ε ν *
      twistedMetric S.basis (orbitMetric S x) a ε γ = if ν = γ then 1 else 0 := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hsymm : (orbitMetricInv S x).IsSymm := Matrix.ext fun i j ↦ orbitMetricInv_symm S hxP j i
  rw [← sum_twistedMetricInv_mul_twistedMetric S.basis
    (orbitMetricInv_mul_orbitMetric S hxP) a ν γ]
  exact Finset.sum_congr rfl fun ε _ ↦ by rw [(twistedMetricInv_symm S.basis hsymm a).apply ε ν]

private lemma pderiv_twistedMetric_coord (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (T : Idx nP nV) (a : G) (μ ν : Fin nG) :
    pderiv T (fun y ↦ twistedMetric S.basis (orbitMetric S y) a μ ν) x =
      ∑ μ', ∑ ν', adMatrix S.basis a μ' μ * adMatrix S.basis a ν' ν *
        pderiv T (fun y ↦ orbitMetric S y μ' ν') x := by
  have hd (μ' ν') := differentiableAt_of_contDiffOn (isOpen_fullDomain S) (by norm_num)
    (contDiffOn_orbitMetric_entry S μ' ν') hx
  rw [show (fun y ↦ twistedMetric S.basis (orbitMetric S y) a μ ν) = fun y ↦ ∑ μ', ∑ ν',
      (adMatrix S.basis a μ' μ * adMatrix S.basis a ν' ν) * orbitMetric S y μ' ν' from
      funext fun _ ↦ twistedMetric_apply ..,
    pderiv_sum Finset.univ T fun _ _ ↦ DifferentiableAt.fun_sum fun _ _ ↦ (hd _ _).const_mul _]
  exact Finset.sum_congr rfl fun _ _ ↦ (pderiv_sum Finset.univ T fun _ _ ↦
    (hd _ _).const_mul _).trans (Finset.sum_congr rfl fun _ _ ↦ pderiv_const_mul T _ _ x)

private lemma horizDeriv_twistedMetric (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (B : Idx nP nV) (a : G) (μ ν : Fin nG) :
    horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a =
      ∑ T : Idx nP nV, projN S x T B * ((∑ μ', ∑ ν', adMatrix S.basis a μ' μ *
          adMatrix S.basis a ν' ν * pderiv T (fun y ↦ orbitMetric S y μ' ν') x) -
        ∑ α, twistedMechConn S x a α T * ∑ φ, (structConst S.basis φ α μ *
          twistedMetric S.basis (orbitMetric S x) a φ ν + structConst S.basis φ α ν *
          twistedMetric S.basis (orbitMetric S x) a μ φ)) := by
  rw [horizDeriv_def]; refine Finset.sum_congr rfl fun T _ ↦ congrArg (projN S x T B * ·) ?_
  rw [pderiv_twistedMetric_coord S hx T a μ ν]; congr 1
  exact Finset.sum_congr rfl fun α _ ↦ by rw [leftField_def, leftDeriv_twistedMetric]

private lemma contMDiff_horizDeriv_twistedMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (B : Idx nP nV) (μ ν : Fin nG) :
    ContMDiff I_G 𝓘(ℝ) ∞ (fun a ↦ horizDeriv S B
      (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a) :=
  (ContMDiff.sum fun T _ ↦ contMDiff_const.mul ((ContMDiff.sum fun μ' _ ↦
    ContMDiff.sum fun ν' _ ↦ ((contMDiff_adMatrix_entry S.basis μ' μ).mul
      (contMDiff_adMatrix_entry S.basis ν' ν)).mul contMDiff_const).sub
    (ContMDiff.sum fun α _ ↦ (contMDiff_twistedMechConn S x α T).mul (ContMDiff.sum fun φ _ ↦
      (contMDiff_const.mul (contMDiff_twistedMetric S x φ ν)).add
        (contMDiff_const.mul (contMDiff_twistedMetric S x μ φ)))))).congr
    fun a ↦ horizDeriv_twistedMetric S hx B a μ ν

private lemma contMDiffAt_prod_coord {r : WithTop ℕ∞} (S : GaugeSlice I_G G nP nV nG)
    {φ : CoordSpace nP nV → ℝ} (hφ : ContDiffOn ℝ r φ (fullDomain S))
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) r
      (fun p : CoordSpace nP nV × G ↦ φ p.1) (x, a) :=
  ((hφ.contDiffAt ((isOpen_fullDomain S).mem_nhds hx)).contMDiffAt).comp (x, a) contMDiffAt_fst

omit [FiniteDimensional ℝ E_G] [Group G] [LieGroup I_G ∞ G] in
private lemma contMDiffAt_prod_group {r : WithTop ℕ∞} (hr : r ≤ ∞) {ψ : G → ℝ}
    (hψ : ContMDiff I_G 𝓘(ℝ) ∞ ψ) (x : CoordSpace nP nV) (a : G) :
    ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) r
      (fun p : CoordSpace nP nV × G ↦ ψ p.2) (x, a) :=
  ((hψ.of_le hr).contMDiffAt).comp (x, a) contMDiffAt_snd

private lemma contMDiffAt_twistedMetricInv (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (ε ν : Fin nG) :
    ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (fun p : CoordSpace nP nV × G ↦
      twistedMetricInv S.basis (orbitMetricInv S p.1) p.2 ε ν) (x, a) := by
  simp_rw [twistedMetricInv_apply]
  exact ContMDiffAt.sum (t := Finset.univ) fun μ' _ ↦ ContMDiffAt.sum (t := Finset.univ)
    fun ν' _ ↦ ((contMDiffAt_prod_group (by norm_num) (contMDiff_adMatrixInv_entry S.basis ε μ')
      x a).mul (contMDiffAt_prod_group (by norm_num) (contMDiff_adMatrixInv_entry S.basis ν ν') x
      a)).mul ((contMDiffAt_prod_coord S (contDiffOn_orbitMetricInv_entry S μ' ν') hx a).of_le
      (by norm_num))

private lemma contMDiffAt_horizDeriv_twistedMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (B : Idx nP nV) (μ ν : Fin nG) :
    ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (fun p : CoordSpace nP nV × G ↦
      horizDeriv S B (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) p.1 p.2)
      (x, a) := by
  have pc {φ} (hφ : ContDiffOn ℝ 2 φ (fullDomain S)) := contMDiffAt_prod_coord S hφ hx a
  have pg {ψ} (hψ : ContMDiff I_G 𝓘(ℝ) ∞ ψ) :=
    contMDiffAt_prod_group (r := (2 : WithTop ℕ∞)) (nP := nP) (nV := nV) (by norm_num) hψ x a
  refine (ContMDiffAt.sum (t := Finset.univ) fun T _ ↦ (pc (contDiffOn_projN_entry S T B)).mul
      ((ContMDiffAt.sum (t := Finset.univ) fun μ' _ ↦ ContMDiffAt.sum (t := Finset.univ)
        fun ν' _ ↦ ((pg (contMDiff_adMatrix_entry S.basis μ' μ)).mul
          (pg (contMDiff_adMatrix_entry S.basis ν' ν))).mul (contMDiffAt_prod_coord S
          (contDiffOn_pderiv (isOpen_fullDomain S) (show ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1)
            (fun y ↦ orbitMetric S y μ' ν') (fullDomain S) from
            contDiffOn_orbitMetric_entry S μ' ν') T) hx a)).sub
        (ContMDiffAt.sum (t := Finset.univ) fun α _ ↦
          ((contMDiffAt_twistedMechConn S hx a α T).of_le (by norm_num)).mul
            (ContMDiffAt.sum (t := Finset.univ) fun φ _ ↦
              ((contMDiffAt_const (c := structConst S.basis φ α μ)).mul
                  (contMDiffAt_twistedMetric S hx a φ ν)).add
                ((contMDiffAt_const (c := structConst S.basis φ α ν)).mul
                  (contMDiffAt_twistedMetric S hx a μ φ)))))).congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_fullDomain S).prod isOpen_univ).mem_nhds ⟨hx, trivial⟩] with p hp
  exact horizDeriv_twistedMetric S hp.1 B p.2 μ ν

/-! ### 1. Nonholonomic Christoffel symbols `checkGamma` and 27-block evaluations -/

/-- Nonholonomic Christoffel symbols $\check\Gamma^{\mathscr D}_{\mathscr A \mathscr B}(x, a)$
of the horizontal-lift frame $(H_A, H_p, L_\alpha)$ (`main.tex` lines 989–1029). -/
def checkGamma (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (D A B : BundleIdx nP nV nG) : ℝ :=
  match D, A, B with
  | Sum.inl D', Sum.inl A', Sum.inl B' => ∑ E, projN S x E A' * horizChristoffel S x D' B' E
  | Sum.inr ε, Sum.inl A', Sum.inl B' => -(1 / 2 : ℝ) * ∑ S_idx, ∑ R_idx,
      projN S x S_idx A' * projN S x R_idx B' * twistedMechCurv S x a ε S_idx R_idx
  | Sum.inl D', Sum.inl A', Sum.inr μ => (1 / 2 : ℝ) * ∑ S_idx, ∑ R_idx, ∑ σ,
      projN S x S_idx A' * horizMetricInv S x D' R_idx * twistedMechCurv S x a σ S_idx R_idx *
        twistedMetric S.basis (orbitMetric S x) a μ σ
  | Sum.inl D', Sum.inr μ, Sum.inl A' => (1 / 2 : ℝ) * ∑ S_idx, ∑ R_idx, ∑ σ,
      projN S x S_idx A' * horizMetricInv S x D' R_idx * twistedMechCurv S x a σ S_idx R_idx *
        twistedMetric S.basis (orbitMetric S x) a μ σ
  | Sum.inr ε, Sum.inl A', Sum.inr μ => (1 / 2 : ℝ) * ∑ ν,
      twistedMetricInv S.basis (orbitMetricInv S x) a ε ν *
        horizDeriv S A' (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a
  | Sum.inr ε, Sum.inr μ, Sum.inl A' => (1 / 2 : ℝ) * ∑ ν,
      twistedMetricInv S.basis (orbitMetricInv S x) a ε ν *
        horizDeriv S A' (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a
  | Sum.inl D', Sum.inr μ, Sum.inr ν => -(1 / 2 : ℝ) * ∑ B', horizMetricInv S x D' B' *
      horizDeriv S B' (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a
  | Sum.inr α, Sum.inr β, Sum.inr γ =>
      orbitGamma S.basis (orbitMetric S x) (orbitMetricInv S x) a α β γ

/-- Defining formula for `checkGamma`. -/
theorem checkGamma_def (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (D A B : BundleIdx nP nV nG) :
    checkGamma S x a D A B = match D, A, B with
  | Sum.inl D', Sum.inl A', Sum.inl B' => ∑ E, projN S x E A' * horizChristoffel S x D' B' E
  | Sum.inr ε, Sum.inl A', Sum.inl B' => -(1 / 2 : ℝ) * ∑ S_idx, ∑ R_idx,
      projN S x S_idx A' * projN S x R_idx B' * twistedMechCurv S x a ε S_idx R_idx
  | Sum.inl D', Sum.inl A', Sum.inr μ => (1 / 2 : ℝ) * ∑ S_idx, ∑ R_idx, ∑ σ,
      projN S x S_idx A' * horizMetricInv S x D' R_idx * twistedMechCurv S x a σ S_idx R_idx *
        twistedMetric S.basis (orbitMetric S x) a μ σ
  | Sum.inl D', Sum.inr μ, Sum.inl A' => (1 / 2 : ℝ) * ∑ S_idx, ∑ R_idx, ∑ σ,
      projN S x S_idx A' * horizMetricInv S x D' R_idx * twistedMechCurv S x a σ S_idx R_idx *
        twistedMetric S.basis (orbitMetric S x) a μ σ
  | Sum.inr ε, Sum.inl A', Sum.inr μ => (1 / 2 : ℝ) * ∑ ν,
      twistedMetricInv S.basis (orbitMetricInv S x) a ε ν *
        horizDeriv S A' (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a
  | Sum.inr ε, Sum.inr μ, Sum.inl A' => (1 / 2 : ℝ) * ∑ ν,
      twistedMetricInv S.basis (orbitMetricInv S x) a ε ν *
        horizDeriv S A' (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a
  | Sum.inl D', Sum.inr μ, Sum.inr ν => -(1 / 2 : ℝ) * ∑ B', horizMetricInv S x D' B' *
      horizDeriv S B' (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a
  | Sum.inr α, Sum.inr β, Sum.inr γ =>
      orbitGamma S.basis (orbitMetric S x) (orbitMetricInv S x) a α β γ := by
  rcases D with D' | α <;> rcases A with A' | β <;> rcases B with B' | γ <;>
    simp [checkGamma.eq_def]

/-- All-horizontal block of `checkGamma`. -/
theorem checkGamma_inl_inl_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (D' A' B' : Idx nP nV) : checkGamma S x a (Sum.inl D') (Sum.inl A') (Sum.inl B') =
      ∑ E : Idx nP nV, projN S x E A' * horizChristoffel S x D' B' E := by rw [checkGamma.eq_def]

/-- Vertical–horizontal–horizontal block of `checkGamma`. -/
theorem checkGamma_inr_inl_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (ε : Fin nG) (A' B' : Idx nP nV) : checkGamma S x a (Sum.inr ε) (Sum.inl A') (Sum.inl B') =
      -(1 / 2 : ℝ) * ∑ S_idx : Idx nP nV, ∑ R_idx : Idx nP nV, projN S x S_idx A' *
        projN S x R_idx B' * twistedMechCurv S x a ε S_idx R_idx := by rw [checkGamma.eq_def]

/-- Relation $\check\Gamma^\epsilon_{\tilde A \tilde B} =
\frac12 \mathbb C^\epsilon_{\tilde A \tilde B}$. -/
theorem checkGamma_inr_inl_inl_eq_half_frameStructConst (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (a : G) (ε : Fin nG) (A' B' : Idx nP nV) :
    checkGamma S x a (Sum.inr ε) (Sum.inl A') (Sum.inl B') =
      (1 / 2 : ℝ) * frameStructConst S x a (Sum.inr ε) (Sum.inl A') (Sum.inl B') := by
  rw [checkGamma_inr_inl_inl, frameStructConst_inr_inl_inl]; ring

/-- Horizontal–horizontal–vertical block of `checkGamma`. -/
theorem checkGamma_inl_inl_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (D' A' : Idx nP nV) (μ : Fin nG) : checkGamma S x a (Sum.inl D') (Sum.inl A') (Sum.inr μ) =
      (1 / 2 : ℝ) * ∑ S_idx : Idx nP nV, ∑ R_idx : Idx nP nV, ∑ σ : Fin nG,
        projN S x S_idx A' * horizMetricInv S x D' R_idx * twistedMechCurv S x a σ S_idx R_idx *
          twistedMetric S.basis (orbitMetric S x) a μ σ := by rw [checkGamma.eq_def]

/-- Horizontal–vertical–horizontal block of `checkGamma`. -/
theorem checkGamma_inl_inr_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (D' : Idx nP nV) (μ : Fin nG) (A' : Idx nP nV) :
    checkGamma S x a (Sum.inl D') (Sum.inr μ) (Sum.inl A') = (1 / 2 : ℝ) * ∑ S_idx : Idx nP nV,
      ∑ R_idx : Idx nP nV, ∑ σ : Fin nG, projN S x S_idx A' * horizMetricInv S x D' R_idx *
        twistedMechCurv S x a σ S_idx R_idx * twistedMetric S.basis (orbitMetric S x) a μ σ := by
  rw [checkGamma.eq_def]

/-- Vertical–horizontal–vertical block of `checkGamma`. -/
theorem checkGamma_inr_inl_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (ε : Fin nG) (A' : Idx nP nV) (μ : Fin nG) :
    checkGamma S x a (Sum.inr ε) (Sum.inl A') (Sum.inr μ) = (1 / 2 : ℝ) * ∑ ν : Fin nG,
      twistedMetricInv S.basis (orbitMetricInv S x) a ε ν *
        horizDeriv S A' (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a := by
  rw [checkGamma.eq_def]

/-- Vertical–vertical–horizontal block of `checkGamma`. -/
theorem checkGamma_inr_inr_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (ε μ : Fin nG) (A' : Idx nP nV) :
    checkGamma S x a (Sum.inr ε) (Sum.inr μ) (Sum.inl A') = (1 / 2 : ℝ) * ∑ ν : Fin nG,
      twistedMetricInv S.basis (orbitMetricInv S x) a ε ν *
        horizDeriv S A' (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a := by
  rw [checkGamma.eq_def]

/-- Horizontal–vertical–vertical block of `checkGamma`. -/
theorem checkGamma_inl_inr_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (D' : Idx nP nV) (μ ν : Fin nG) : checkGamma S x a (Sum.inl D') (Sum.inr μ) (Sum.inr ν) =
      -(1 / 2 : ℝ) * ∑ B' : Idx nP nV, horizMetricInv S x D' B' *
        horizDeriv S B' (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a := by
  rw [checkGamma.eq_def]

/-- Purely vertical block $\check\Gamma^\alpha_{\beta\gamma}$ (`main.tex` line 1028). -/
theorem checkGamma_inr_inr_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV) (a : G)
    (α β γ : Fin nG) : checkGamma S x a (Sum.inr α) (Sum.inr β) (Sum.inr γ) =
      orbitGamma S.basis (orbitMetric S x) (orbitMetricInv S x) a α β γ := by
  rw [checkGamma.eq_def]

/-- Block 1 (`main.tex` line 990): $\check\Gamma^D_{AB}$. -/
theorem checkGamma_inl_inl_inl_inl_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (D A B : Fin nP) : checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inl (Sum.inl A))
      (Sum.inl (Sum.inl B)) = ∑ E : Idx nP nV, projN S x E (Sum.inl A) *
      horizChristoffel S x (Sum.inl D) (Sum.inl B) E := checkGamma_inl_inl_inl ..

/-- Block 2 (`main.tex` line 992): $\check\Gamma^a_{AB}$. -/
theorem checkGamma_inl_inr_inl_inl_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (q : Fin nV) (A B : Fin nP) : checkGamma S x a (Sum.inl (Sum.inr q))
      (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inl B)) = ∑ E : Idx nP nV, projN S x E (Sum.inl A) *
      horizChristoffel S x (Sum.inr q) (Sum.inl B) E := checkGamma_inl_inl_inl ..

/-- Block 3 (`main.tex` line 994): $\check\Gamma^D_{Ab}$. -/
theorem checkGamma_inl_inl_inl_inl_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (D A : Fin nP) (b : Fin nV) : checkGamma S x a (Sum.inl (Sum.inl D))
      (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b)) = ∑ E : Idx nP nV, projN S x E (Sum.inl A) *
      horizChristoffel S x (Sum.inl D) (Sum.inr b) E := checkGamma_inl_inl_inl ..

/-- Block 4 (`main.tex` line 996): $\check\Gamma^p_{Ab}$. -/
theorem checkGamma_inl_inr_inl_inl_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (p : Fin nV) (A : Fin nP) (b : Fin nV) : checkGamma S x a (Sum.inl (Sum.inr p))
      (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b)) = ∑ E : Idx nP nV, projN S x E (Sum.inl A) *
      horizChristoffel S x (Sum.inr p) (Sum.inr b) E := checkGamma_inl_inl_inl ..

private lemma checkGamma_inl_inr_idx_eq (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (D' : Idx nP nV) (c : Fin nV) (B' : Idx nP nV) :
    checkGamma S x a (Sum.inl D') (Sum.inl (Sum.inr c)) (Sum.inl B') =
      horizChristoffel S x D' (Sum.inr c) B' := by
  rw [checkGamma_inl_inl_inl, Fintype.sum_sum_type]
  simp [projN_inl_inr, projN_inr_inr, horizChristoffel_symm S ((mem_fullDomain S x).mp hx)]

/-- Block 5 (`main.tex` line 990): $\check\Gamma^D_{ab} = {}^{\mathrm H}\Gamma^D_{ab}$. -/
theorem checkGamma_inl_inl_inl_inr_inr (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (D : Fin nP) (c b : Fin nV) : checkGamma S x a
      (Sum.inl (Sum.inl D)) (Sum.inl (Sum.inr c)) (Sum.inl (Sum.inr b)) =
      horizChristoffel S x (Sum.inl D) (Sum.inr c) (Sum.inr b) :=
  checkGamma_inl_inr_idx_eq S hx a (Sum.inl D) c (Sum.inr b)

/-- Block 6 (`main.tex` line 992): $\check\Gamma^q_{ab} = {}^{\mathrm H}\Gamma^q_{ab}$. -/
theorem checkGamma_inl_inr_inl_inr_inr (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (q c b : Fin nV) : checkGamma S x a (Sum.inl (Sum.inr q))
      (Sum.inl (Sum.inr c)) (Sum.inl (Sum.inr b)) =
      horizChristoffel S x (Sum.inr q) (Sum.inr c) (Sum.inr b) :=
  checkGamma_inl_inr_idx_eq S hx a (Sum.inr q) c (Sum.inr b)

/-- Block 7 (`main.tex` line 994): $\check\Gamma^D_{aB} = {}^{\mathrm H}\Gamma^D_{aB}$. -/
theorem checkGamma_inl_inl_inl_inr_inl (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (D : Fin nP) (c : Fin nV) (B : Fin nP) : checkGamma S x a
      (Sum.inl (Sum.inl D)) (Sum.inl (Sum.inr c)) (Sum.inl (Sum.inl B)) =
      horizChristoffel S x (Sum.inl D) (Sum.inr c) (Sum.inl B) :=
  checkGamma_inl_inr_idx_eq S hx a (Sum.inl D) c (Sum.inl B)

/-- Block 8 (`main.tex` line 996, replacing line 860's duplicate):
$\check\Gamma^p_{aB} = {}^{\mathrm H}\Gamma^p_{aB}$. -/
theorem checkGamma_inl_inr_inl_inr_inl (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (p c : Fin nV) (B : Fin nP) : checkGamma S x a
      (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inr c)) (Sum.inl (Sum.inl B)) =
      horizChristoffel S x (Sum.inr p) (Sum.inr c) (Sum.inl B) :=
  checkGamma_inl_inr_idx_eq S hx a (Sum.inr p) c (Sum.inl B)

private lemma checkGamma_inl_idx_inr_split (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (D' : Idx nP nV) (c : Fin nV) (μ : Fin nG) :
    checkGamma S x a (Sum.inl D') (Sum.inl (Sum.inr c)) (Sum.inr μ) = -(1 / 2 : ℝ) * ∑ σ,
      (∑ T, horizMetricInv S x D' (Sum.inl T) * twistedMechCurv S x a σ (Sum.inl T) (Sum.inr c) +
        ∑ b, horizMetricInv S x D' (Sum.inr b) *
          twistedMechCurv S x a σ (Sum.inr b) (Sum.inr c)) *
      twistedMetric S.basis (orbitMetric S x) a μ σ := by
  rw [checkGamma_inl_inl_inr, Fintype.sum_sum_type]
  simp only [projN_inl_inr, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single c (fun p _ hp ↦ by simp [projN_inr_inr, hp]) (by simp)]
  simp only [projN_inr_inr, ↓reduceIte, one_mul]; rw [Finset.sum_comm]
  rw [show (1 / 2 : ℝ) * ∑ σ, ∑ R_idx, horizMetricInv S x D' R_idx *
        twistedMechCurv S x a σ (Sum.inr c) R_idx *
        twistedMetric S.basis (orbitMetric S x) a μ σ =
      -(1 / 2 : ℝ) * ∑ σ, (∑ R_idx, horizMetricInv S x D' R_idx *
        twistedMechCurv S x a σ R_idx (Sum.inr c)) *
        twistedMetric S.basis (orbitMetric S x) a μ σ by
    rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← neg_mul, ← Finset.sum_neg_distrib, ← Finset.sum_mul]; congr 1
    exact Finset.sum_congr rfl fun R_idx _ ↦ by
      rw [twistedMechCurv_antisymm S x a σ (Sum.inr c) R_idx]; ring]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦ congrArg (· * _) (Fintype.sum_sum_type _)

/-- Block 9 (`main.tex` line 998): $\check\Gamma^D_{a\mu}$. -/
theorem checkGamma_inl_inl_inl_inr_grp (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (D : Fin nP) (c : Fin nV) (μ : Fin nG) : checkGamma S x a (Sum.inl (Sum.inl D))
      (Sum.inl (Sum.inr c)) (Sum.inr μ) = -(1 / 2 : ℝ) * ∑ σ, (∑ T, horizMetricInv S x
      (Sum.inl D) (Sum.inl T) * twistedMechCurv S x a σ (Sum.inl T) (Sum.inr c) + ∑ b,
      horizMetricInv S x (Sum.inl D) (Sum.inr b) *
        twistedMechCurv S x a σ (Sum.inr b) (Sum.inr c)) *
      twistedMetric S.basis (orbitMetric S x) a μ σ :=
  checkGamma_inl_idx_inr_split S x a (Sum.inl D) c μ

/-- Block 10 (`main.tex` line 998): $\check\Gamma^D_{\mu a} = \check\Gamma^D_{a\mu}$. -/
theorem checkGamma_inl_inl_grp_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (D : Fin nP) (μ : Fin nG) (c : Fin nV) : checkGamma S x a (Sum.inl (Sum.inl D))
      (Sum.inr μ) (Sum.inl (Sum.inr c)) = checkGamma S x a (Sum.inl (Sum.inl D))
      (Sum.inl (Sum.inr c)) (Sum.inr μ) := by rw [checkGamma_inl_inr_inl, checkGamma_inl_inl_inr]

/-- Block 11 (`main.tex` line 1000): $\check\Gamma^q_{a\mu}$. -/
theorem checkGamma_inl_inr_inl_inr_grp (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (q c : Fin nV) (μ : Fin nG) : checkGamma S x a (Sum.inl (Sum.inr q))
      (Sum.inl (Sum.inr c)) (Sum.inr μ) = -(1 / 2 : ℝ) * ∑ σ, (∑ E, horizMetricInv S x
      (Sum.inr q) (Sum.inl E) * twistedMechCurv S x a σ (Sum.inl E) (Sum.inr c) + ∑ b,
      horizMetricInv S x (Sum.inr q) (Sum.inr b) *
        twistedMechCurv S x a σ (Sum.inr b) (Sum.inr c)) *
      twistedMetric S.basis (orbitMetric S x) a μ σ :=
  checkGamma_inl_idx_inr_split S x a (Sum.inr q) c μ

/-- Block 12 (`main.tex` line 1000): $\check\Gamma^q_{\mu a} = \check\Gamma^q_{a\mu}$. -/
theorem checkGamma_inl_inr_grp_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (q : Fin nV) (μ : Fin nG) (c : Fin nV) : checkGamma S x a (Sum.inl (Sum.inr q))
      (Sum.inr μ) (Sum.inl (Sum.inr c)) = checkGamma S x a (Sum.inl (Sum.inr q))
      (Sum.inl (Sum.inr c)) (Sum.inr μ) := by rw [checkGamma_inl_inr_inl, checkGamma_inl_inl_inr]

private lemma checkGamma_inl_inl_inr_split (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (D' : Idx nP nV) (A : Fin nP) (μ : Fin nG) :
    checkGamma S x a (Sum.inl D') (Sum.inl (Sum.inl A)) (Sum.inr μ) = (1 / 2 : ℝ) * ∑ σ,
      (∑ S' : Fin nP, projN S x (Sum.inl S') (Sum.inl A) *
          (∑ R : Fin nP, horizMetricInv S x D' (Sum.inl R) *
              twistedMechCurv S x a σ (Sum.inl S') (Sum.inl R) +
            ∑ p : Fin nV, horizMetricInv S x D' (Sum.inr p) *
              twistedMechCurv S x a σ (Sum.inl S') (Sum.inr p)) +
        ∑ q : Fin nV, projN S x (Sum.inr q) (Sum.inl A) *
          (∑ R : Fin nP, horizMetricInv S x D' (Sum.inl R) *
              twistedMechCurv S x a σ (Sum.inr q) (Sum.inl R) +
            ∑ p : Fin nV, horizMetricInv S x D' (Sum.inr p) *
              twistedMechCurv S x a σ (Sum.inr q) (Sum.inr p))) *
      twistedMetric S.basis (orbitMetric S x) a μ σ := by
  rw [checkGamma_inl_inl_inr]; congr 1; rw [sum_comm_2_1]
  simp_rw [← Finset.sum_mul]; refine Finset.sum_congr rfl fun σ _ ↦ congrArg (· * _) ?_
  rw [Fintype.sum_sum_type]; simp_rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦
    congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Block 13 (`main.tex` line 1002): $\check\Gamma^D_{A\mu}$. -/
theorem checkGamma_inl_inl_inl_inl_grp (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (D A : Fin nP) (μ : Fin nG) : checkGamma S x a (Sum.inl (Sum.inl D))
      (Sum.inl (Sum.inl A)) (Sum.inr μ) = (1 / 2 : ℝ) * ∑ σ,
      (∑ S' : Fin nP, projN S x (Sum.inl S') (Sum.inl A) *
          (∑ R : Fin nP, horizMetricInv S x (Sum.inl D) (Sum.inl R) * twistedMechCurv S x a σ
            (Sum.inl S') (Sum.inl R) + ∑ p : Fin nV, horizMetricInv S x (Sum.inl D) (Sum.inr p) *
            twistedMechCurv S x a σ (Sum.inl S') (Sum.inr p)) +
        ∑ q : Fin nV, projN S x (Sum.inr q) (Sum.inl A) *
          (∑ R : Fin nP, horizMetricInv S x (Sum.inl D) (Sum.inl R) * twistedMechCurv S x a σ
            (Sum.inr q) (Sum.inl R) + ∑ p : Fin nV, horizMetricInv S x (Sum.inl D) (Sum.inr p) *
            twistedMechCurv S x a σ (Sum.inr q) (Sum.inr p))) *
      twistedMetric S.basis (orbitMetric S x) a μ σ :=
  checkGamma_inl_inl_inr_split S x a (Sum.inl D) A μ

/-- Block 14 (`main.tex` line 1006): $\check\Gamma^D_{\mu A} = \check\Gamma^D_{A\mu}$. -/
theorem checkGamma_inl_inl_grp_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (D : Fin nP) (μ : Fin nG) (A : Fin nP) : checkGamma S x a (Sum.inl (Sum.inl D))
      (Sum.inr μ) (Sum.inl (Sum.inl A)) = checkGamma S x a (Sum.inl (Sum.inl D))
      (Sum.inl (Sum.inl A)) (Sum.inr μ) := by rw [checkGamma_inl_inr_inl, checkGamma_inl_inl_inr]

/-- Block 15 (`main.tex` line 1008): $\check\Gamma^q_{A\mu}$. -/
theorem checkGamma_inl_inr_inl_inl_grp (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (q : Fin nV) (A : Fin nP) (μ : Fin nG) : checkGamma S x a (Sum.inl (Sum.inr q))
      (Sum.inl (Sum.inl A)) (Sum.inr μ) = (1 / 2 : ℝ) * ∑ σ,
      (∑ S' : Fin nP, projN S x (Sum.inl S') (Sum.inl A) *
          (∑ R : Fin nP, horizMetricInv S x (Sum.inr q) (Sum.inl R) * twistedMechCurv S x a σ
            (Sum.inl S') (Sum.inl R) + ∑ p : Fin nV, horizMetricInv S x (Sum.inr q) (Sum.inr p) *
            twistedMechCurv S x a σ (Sum.inl S') (Sum.inr p)) +
        ∑ p : Fin nV, projN S x (Sum.inr p) (Sum.inl A) *
          (∑ R : Fin nP, horizMetricInv S x (Sum.inr q) (Sum.inl R) * twistedMechCurv S x a σ
            (Sum.inr p) (Sum.inl R) + ∑ r : Fin nV, horizMetricInv S x (Sum.inr q) (Sum.inr r) *
            twistedMechCurv S x a σ (Sum.inr p) (Sum.inr r))) *
      twistedMetric S.basis (orbitMetric S x) a μ σ :=
  checkGamma_inl_inl_inr_split S x a (Sum.inr q) A μ

/-- Block 16 (`main.tex` line 1012): $\check\Gamma^q_{\mu A} = \check\Gamma^q_{A\mu}$. -/
theorem checkGamma_inl_inr_grp_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (q : Fin nV) (μ : Fin nG) (A : Fin nP) : checkGamma S x a (Sum.inl (Sum.inr q))
      (Sum.inr μ) (Sum.inl (Sum.inl A)) = checkGamma S x a (Sum.inl (Sum.inr q))
      (Sum.inl (Sum.inl A)) (Sum.inr μ) := by rw [checkGamma_inl_inr_inl, checkGamma_inl_inl_inr]

/-- Block 17 (`main.tex` line 1014): $\check\Gamma^\epsilon_{AB}$. -/
theorem checkGamma_inr_inl_inl_inl_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (ε : Fin nG) (A B : Fin nP) : checkGamma S x a (Sum.inr ε) (Sum.inl (Sum.inl A))
      (Sum.inl (Sum.inl B)) = (1 / 2 : ℝ) * ∑ E : Fin nP, projN S x (Sum.inl E) (Sum.inl A) *
        (∑ D : Fin nP, projN S x (Sum.inl D) (Sum.inl B) *
            twistedMechCurv S x a ε (Sum.inl D) (Sum.inl E) +
          ∑ p : Fin nV, projN S x (Sum.inr p) (Sum.inl B) *
            twistedMechCurv S x a ε (Sum.inr p) (Sum.inl E)) +
      (1 / 2 : ℝ) * ∑ p : Fin nV, projN S x (Sum.inr p) (Sum.inl A) *
        (∑ E : Fin nP, projN S x (Sum.inl E) (Sum.inl B) *
            twistedMechCurv S x a ε (Sum.inl E) (Sum.inr p) +
          ∑ q : Fin nV, projN S x (Sum.inr q) (Sum.inl B) *
            twistedMechCurv S x a ε (Sum.inr q) (Sum.inr p)) := by
  rw [checkGamma_inr_inl_inl, Fintype.sum_sum_type]
  have hs (S_idx : Idx nP nV) : (∑ R_idx, projN S x S_idx (Sum.inl A) * projN S x R_idx
        (Sum.inl B) * twistedMechCurv S x a ε S_idx R_idx) =
      -(projN S x S_idx (Sum.inl A) * (∑ D : Fin nP, projN S x (Sum.inl D) (Sum.inl B) *
          twistedMechCurv S x a ε (Sum.inl D) S_idx + ∑ p : Fin nV, projN S x (Sum.inr p)
          (Sum.inl B) * twistedMechCurv S x a ε (Sum.inr p) S_idx)) := by
    rw [Fintype.sum_sum_type (α₁ := Fin nP) (α₂ := Fin nV), mul_add, Finset.mul_sum,
      Finset.mul_sum, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [twistedMechCurv_antisymm S x a ε S_idx]; ring
  simp_rw [hs, Finset.sum_neg_distrib]; ring

/-- Block 18 (`main.tex` line 1018): $\check\Gamma^\epsilon_{Ab}$. -/
theorem checkGamma_inr_inl_inl_inl_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (ε : Fin nG) (A : Fin nP) (b : Fin nV) : checkGamma S x a (Sum.inr ε)
      (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b)) = (1 / 2 : ℝ) * (-∑ E, projN S x (Sum.inl E)
      (Sum.inl A) * twistedMechCurv S x a ε (Sum.inl E) (Sum.inr b) - ∑ q, projN S x (Sum.inr q)
      (Sum.inl A) * twistedMechCurv S x a ε (Sum.inr q) (Sum.inr b)) := by
  rw [checkGamma_inr_inl_inl_eq_half_frameStructConst, frameStructConst_inr_inl_inl_inr]

/-- Block 19 (`main.tex` line 1020): $\check\Gamma^\epsilon_{aB}$. -/
theorem checkGamma_inr_inl_inl_inr_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (ε : Fin nG) (c : Fin nV) (B : Fin nP) : checkGamma S x a (Sum.inr ε)
      (Sum.inl (Sum.inr c)) (Sum.inl (Sum.inl B)) = (1 / 2 : ℝ) * (∑ E, projN S x (Sum.inl E)
      (Sum.inl B) * twistedMechCurv S x a ε (Sum.inl E) (Sum.inr c) + ∑ q, projN S x (Sum.inr q)
      (Sum.inl B) * twistedMechCurv S x a ε (Sum.inr q) (Sum.inr c)) := by
  rw [checkGamma_inr_inl_inl_eq_half_frameStructConst, frameStructConst_inr_inl_inr_inl]

/-- Block 20 (`main.tex` line 1022): $\check\Gamma^\epsilon_{ab}$. -/
theorem checkGamma_inr_inl_inl_inr_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (ε : Fin nG) (c b : Fin nV) : checkGamma S x a (Sum.inr ε) (Sum.inl (Sum.inr c))
      (Sum.inl (Sum.inr b)) = -(1 / 2 : ℝ) * twistedMechCurv S x a ε (Sum.inr c) (Sum.inr b) := by
  rw [checkGamma_inr_inl_inl_eq_half_frameStructConst, frameStructConst_inr_inl_inr_inr]; ring

/-- Block 21 (`main.tex` line 1022): $\check\Gamma^\epsilon_{A\mu}$. -/
theorem checkGamma_inr_inl_inl_grp (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (ε : Fin nG) (A : Fin nP) (μ : Fin nG) : checkGamma S x a (Sum.inr ε)
      (Sum.inl (Sum.inl A)) (Sum.inr μ) = (1 / 2 : ℝ) * ∑ ν, twistedMetricInv S.basis
      (orbitMetricInv S x) a ε ν * horizDeriv S (Sum.inl A) (fun y b ↦ twistedMetric S.basis
      (orbitMetric S y) b μ ν) x a := checkGamma_inr_inl_inr ..

/-- Block 22 (`main.tex` line 870/1022): $\check\Gamma^\epsilon_{\mu A}$. -/
theorem checkGamma_inr_grp_inl_inl (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (ε μ : Fin nG) (A : Fin nP) : checkGamma S x a (Sum.inr ε) (Sum.inr μ)
      (Sum.inl (Sum.inl A)) = checkGamma S x a (Sum.inr ε) (Sum.inl (Sum.inl A)) (Sum.inr μ) :=
  by rw [checkGamma_inr_inr_inl, checkGamma_inr_inl_inr]

/-- Block 23 (`main.tex` line 1022): $\check\Gamma^\epsilon_{a\mu}$. -/
theorem checkGamma_inr_inl_inr_grp (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (ε : Fin nG) (c : Fin nV) (μ : Fin nG) : checkGamma S x a (Sum.inr ε)
      (Sum.inl (Sum.inr c)) (Sum.inr μ) = (1 / 2 : ℝ) * ∑ ν, twistedMetricInv S.basis
      (orbitMetricInv S x) a ε ν * horizDeriv S (Sum.inr c) (fun y b ↦ twistedMetric S.basis
      (orbitMetric S y) b μ ν) x a := checkGamma_inr_inl_inr ..

/-- Block 24 (`main.tex` line 1022): $\check\Gamma^\epsilon_{\mu a}$. -/
theorem checkGamma_inr_grp_inl_inr (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (ε μ : Fin nG) (c : Fin nV) : checkGamma S x a (Sum.inr ε) (Sum.inr μ)
      (Sum.inl (Sum.inr c)) = checkGamma S x a (Sum.inr ε) (Sum.inl (Sum.inr c)) (Sum.inr μ) :=
  by rw [checkGamma_inr_inr_inl, checkGamma_inr_inl_inr]

/-- Block 25 (`main.tex` line 1024): $\check\Gamma^D_{\mu\nu}$. -/
theorem checkGamma_inl_inl_grp_grp (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (D : Fin nP) (μ ν : Fin nG) : checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inr μ)
      (Sum.inr ν) = -(1 / 2 : ℝ) * (∑ C : Fin nP, horizMetricInv S x (Sum.inl D) (Sum.inl C) *
        horizDeriv S (Sum.inl C) (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a +
      ∑ b : Fin nV, horizMetricInv S x (Sum.inl D) (Sum.inr b) * horizDeriv S (Sum.inr b)
        (fun y b' ↦ twistedMetric S.basis (orbitMetric S y) b' μ ν) x a) := by
  rw [checkGamma_inl_inr_inr, Fintype.sum_sum_type]

/-- Block 26 (`main.tex` line 1026): $\check\Gamma^q_{\mu\nu}$. -/
theorem checkGamma_inl_inr_grp_grp (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (q : Fin nV) (μ ν : Fin nG) : checkGamma S x a (Sum.inl (Sum.inr q)) (Sum.inr μ)
      (Sum.inr ν) = -(1 / 2 : ℝ) * (∑ C : Fin nP, horizMetricInv S x (Sum.inr q) (Sum.inl C) *
        horizDeriv S (Sum.inl C) (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a +
      ∑ b : Fin nV, horizMetricInv S x (Sum.inr q) (Sum.inr b) * horizDeriv S (Sum.inr b)
        (fun y b' ↦ twistedMetric S.basis (orbitMetric S y) b' μ ν) x a) := by
  rw [checkGamma_inl_inr_inr, Fintype.sum_sum_type]

/-- Block 27 (`main.tex` line 1028): expanded $\check\Gamma^\alpha_{\beta\gamma}$ on
`fullDomain S`. -/
theorem checkGamma_inr_grp_grp (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (α β γ : Fin nG) :
    checkGamma S x a (Sum.inr α) (Sum.inr β) (Sum.inr γ) =
      (1 / 2 : ℝ) * ∑ μ : Fin nG, twistedMetricInv S.basis (orbitMetricInv S x) a α μ *
        (∑ ε : Fin nG, structConst S.basis ε β γ *
            twistedMetric S.basis (orbitMetric S x) a ε μ -
          ∑ ε : Fin nG, structConst S.basis ε μ γ *
            twistedMetric S.basis (orbitMetric S x) a ε β -
          ∑ ε : Fin nG, structConst S.basis ε μ β *
            twistedMetric S.basis (orbitMetric S x) a ε γ) := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hd : (orbitMetric S x).IsSymm := Matrix.ext fun i j ↦ orbitMetric_symm S hxP j i
  rw [checkGamma_inr_inr_inr, orbitGamma_def]
  refine congrArg _ (Finset.sum_congr rfl fun μ _ ↦ congrArg _ ?_)
  simp only [Finset.sum_sub_distrib]; congr 1
  · congr 1; exact Finset.sum_congr rfl fun ε _ ↦ by
      rw [(twistedMetric_symm S.basis hd a).apply β ε]
  · exact Finset.sum_congr rfl fun ε _ ↦ by rw [(twistedMetric_symm S.basis hd a).apply γ ε]

/-! ### 2. Symmetries, projector invariance, and `main.tex` line 986 class equivalence -/

/-- Symmetry $\check\Gamma^\epsilon_{\tilde A \mu} = \check\Gamma^\epsilon_{\mu \tilde A}$. -/
theorem checkGamma_inr_inl_inr_symm (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (ε : Fin nG) (A : Idx nP nV) (μ : Fin nG) :
    checkGamma S x a (Sum.inr ε) (Sum.inl A) (Sum.inr μ) =
      checkGamma S x a (Sum.inr ε) (Sum.inr μ) (Sum.inl A) := by
  rw [checkGamma_inr_inl_inr, checkGamma_inr_inr_inl]

/-- Symmetry $\check\Gamma^{\tilde D}_{\tilde A \mu} =
\check\Gamma^{\tilde D}_{\mu \tilde A}$. -/
theorem checkGamma_inl_inl_inr_symm (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (D A : Idx nP nV) (μ : Fin nG) :
    checkGamma S x a (Sum.inl D) (Sum.inl A) (Sum.inr μ) =
      checkGamma S x a (Sum.inl D) (Sum.inr μ) (Sum.inl A) := by
  rw [checkGamma_inl_inl_inr, checkGamma_inl_inr_inl]

/-- Antisymmetry $\check\Gamma^\epsilon_{\tilde A \tilde B} =
-\check\Gamma^\epsilon_{\tilde B \tilde A}$. -/
theorem checkGamma_inr_inl_inl_antisymm (S : GaugeSlice I_G G nP nV nG) (x : CoordSpace nP nV)
    (a : G) (ε : Fin nG) (A B : Idx nP nV) :
    checkGamma S x a (Sum.inr ε) (Sum.inl A) (Sum.inl B) =
      -checkGamma S x a (Sum.inr ε) (Sum.inl B) (Sum.inl A) := by
  rw [checkGamma_inr_inl_inl_eq_half_frameStructConst,
    checkGamma_inr_inl_inl_eq_half_frameStructConst,
    frameStructConst_antisymm S x a (Sum.inr ε) (Sum.inl A) (Sum.inl B)]; ring

/-- Symmetry $\check\Gamma^{\tilde D}_{\mu\nu} = \check\Gamma^{\tilde D}_{\nu\mu}$ on
`fullDomain S`. -/
theorem checkGamma_inl_inr_inr_symm (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (D : Idx nP nV) (μ ν : Fin nG) :
    checkGamma S x a (Sum.inl D) (Sum.inr μ) (Sum.inr ν) =
      checkGamma S x a (Sum.inl D) (Sum.inr ν) (Sum.inr μ) := by
  rw [checkGamma_inl_inr_inr, checkGamma_inl_inr_inr]; congr 1
  refine Finset.sum_congr rfl fun B _ ↦ congrArg _ ?_
  refine horizDeriv_congr_coord S hx B (fun y hy b ↦ ?_) a
  have hd : (orbitMetric S y).IsSymm := by
    ext i j; exact orbitMetric_symm S ((mem_fullDomain S y).mp hy) j i
  exact (twistedMetric_symm S.basis hd b).apply ν μ

/-- Projector invariance $\sum_{\tilde R} N^{\tilde A}_{\tilde R}
\check\Gamma^{\tilde R}_{\mathscr C \mathscr D} =
\check\Gamma^{\tilde A}_{\mathscr C \mathscr D}$ on `fullDomain S`. -/
theorem sum_projN_mul_checkGamma_inl (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (A : Idx nP nV) (C D : BundleIdx nP nV nG) :
    ∑ R : Idx nP nV, projN S x A R * checkGamma S x a (Sum.inl R) C D =
      checkGamma S x a (Sum.inl A) C D := by
  have hcurv (E' : Idx nP nV) (ν : Fin nG) :
      (∑ R, projN S x A R * ((1 / 2 : ℝ) * ∑ S_idx, ∑ R_idx, ∑ σ,
        projN S x S_idx E' * horizMetricInv S x R R_idx * twistedMechCurv S x a σ S_idx R_idx *
          twistedMetric S.basis (orbitMetric S x) a ν σ)) =
      (1 / 2 : ℝ) * ∑ S_idx, ∑ R_idx, ∑ σ, projN S x S_idx E' * horizMetricInv S x A R_idx *
        twistedMechCurv S x a σ S_idx R_idx * twistedMetric S.basis (orbitMetric S x) a ν σ := by
    simp only [Finset.mul_sum]; rw [sum_comm_4_231]; conv_rhs => rw [sum_comm_2_1]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun S_idx _ ↦
      Finset.sum_congr rfl fun R_idx _ ↦ ?_
    rw [← sum_projN_mul_horizMetricInv S hx A R_idx]; simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rcases C with C' | μ <;> rcases D with D' | ν
  · simp_rw [checkGamma_inl_inl_inl, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun E _ ↦ by
      simp_rw [mul_left_comm (projN S x A _) (projN S x E _), ← Finset.mul_sum,
        sum_projN_mul_horizChristoffel S hx A D' E]
  · simp_rw [checkGamma_inl_inl_inr]; exact hcurv C' ν
  · simp_rw [checkGamma_inl_inr_inl]; exact hcurv D' μ
  · simp_rw [checkGamma_inl_inr_inr, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B' _ ↦ ?_
    rw [← sum_projN_mul_horizMetricInv S hx A B', Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Dual-form annihilation $\sum_{\tilde R} \Lambda^\alpha_{\tilde R}
\check\Gamma^{\tilde R}_{\mathscr C \mathscr D} = 0$ on `fullDomain S`. -/
theorem sum_lambdaFull_mul_checkGamma_inl_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (α : Fin nG)
    (C D : BundleIdx nP nV nG) :
    ∑ R : Idx nP nV, lambdaFull S x α R * checkGamma S x a (Sum.inl R) C D = 0 := by
  rw [show (∑ R, lambdaFull S x α R * checkGamma S x a (Sum.inl R) C D) =
      ∑ R, lambdaFull S x α R * ∑ T, projN S x R T * checkGamma S x a (Sum.inl T) C D from
    Finset.sum_congr rfl fun R _ ↦ by rw [sum_projN_mul_checkGamma_inl S hx a R C D]]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun T _ ↦ ?_
  simp_rw [← mul_assoc]; rw [← Finset.sum_mul, sum_lambdaFull_mul_projN S hx, zero_mul]

/-- `main.tex` line 986 class equivalence: $N \tilde G^{-1} N^\top = h$. -/
theorem sum_projN_mul_metricFullInv_mul_projN (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (A T : Idx nP nV) :
    ∑ R : Idx nP nV, projN S x A R * (∑ F : Idx nP nV, metricFullInv S x R F * projN S x T F) =
      horizMetricInv S x A T := by
  rw [horizMetricInv_apply]; refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun F _ ↦ by ring

/-- Explicit `main.tex` line 986 difference formula:
$(\tilde G^{\tilde D \tilde F} N^{\tilde T}_{\tilde F} - h^{\tilde D \tilde T})$ lies in
$\ker N$. -/
theorem sum_metricFullInv_sub_horizMetricInv_mul_projN (S : GaugeSlice I_G G nP nV nG)
    (x : CoordSpace nP nV) (D T : Idx nP nV) :
    (∑ F, metricFullInv S x D F * projN S x T F) - horizMetricInv S x D T =
      ∑ σ, killingFull S σ x D *
        ∑ E, ∑ F, lambdaFull S x σ E * metricFullInv S x E F * projN S x T F := by
  rw [horizMetricInv_apply]
  simp_rw [mul_assoc (projN S x D _), ← Finset.mul_sum]
  rw [show (∑ F, metricFullInv S x D F * projN S x T F) =
      ∑ E, (if D = E then (1 : ℝ) else 0) * ∑ F, metricFullInv S x E F * projN S x T F by simp,
    ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, show ∀ E, (if D = E then (1 : ℝ) else 0) - projN S x D E =
      ∑ σ, killingFull S σ x D * lambdaFull S x σ E from fun E ↦ by rw [projN_apply]; ring,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun E _ ↦
    Finset.sum_congr rfl fun F _ ↦ by ring

/-- Vanishing of the `main.tex` line 986 difference under $N$ on `fullDomain S`: the two
Christoffel representations belong to the same equivalence class. -/
theorem sum_projN_mul_metricFullInv_sub_horizMetricInv_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (A T : Idx nP nV) :
    ∑ D : Idx nP nV, projN S x A D *
        ((∑ F, metricFullInv S x D F * projN S x T F) - horizMetricInv S x D T) = 0 := by
  simp_rw [sum_metricFullInv_sub_horizMetricInv_mul_projN, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [show (∑ D, ∑ E, ∑ F, projN S x A D * (killingFull S σ x D * (lambdaFull S x σ E *
        metricFullInv S x E F * projN S x T F))) = (∑ D, projN S x A D * killingFull S σ x D) *
        ∑ E, ∑ F, lambdaFull S x σ E * metricFullInv S x E F * projN S x T F by
      rw [Finset.sum_mul]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring,
    projN_mul_killingFull S hx A σ, zero_mul]

/-! ### 3. Nonholonomic Koszul verification (`main.tex` lines 604–970) -/

private lemma frameStructConst_inl_inl_inl_eq (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (E' U V : Idx nP nV) :
    frameStructConst S x a (Sum.inl E') (Sum.inl U) (Sum.inl V) =
      ∑ γ : Fin nG, ∑ R : Idx nP nV,
        (lambdaFull S x γ U * projN S x R V - lambdaFull S x γ V * projN S x R U) *
          pderiv R (fun y ↦ killingFull S γ y E') x := by
  have hK_inr (R' : Fin nP) (γ : Fin nG) (p : Fin nV) :
      pderiv (Sum.inl R') (fun y ↦ killingFull S γ y (Sum.inr p)) x = 0 := by
    simp only [killingFull_inr]; exact pderiv_comp_coordV_inl R' (fun f ↦ killingV S γ f p) x
  have hK_inl (q : Fin nV) (γ : Fin nG) (T : Fin nP) :
      pderiv (Sum.inr q) (fun y ↦ S.killingP γ (coordP y) T) x = 0 :=
    pderiv_comp_coordP_inr q (fun Q ↦ S.killingP γ Q T) x
  rcases E' with T | p <;> rcases U with A' | r <;> rcases V with B' | s
  · rw [frameStructConst_inl_inl_inl_inl]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [Fintype.sum_sum_type]; simp [hK_inl]
  · simp [Fintype.sum_sum_type, hK_inl]
  · simp [Fintype.sum_sum_type, hK_inl]
  · simp
  · rw [frameStructConst_inl_inr_inl_inl_on_domain S hx a p A' B']
    have hbr (α γ : Fin nG) : (∑ q : Fin nV, (killingFull S α x (Sum.inr q) *
          pderiv (Sum.inr q) (fun y ↦ killingFull S γ y (Sum.inr p)) x - killingFull S γ x
          (Sum.inr q) * pderiv (Sum.inr q) (fun y ↦ killingFull S α y (Sum.inr p)) x)) =
        ∑ σ : Fin nG, structConst S.basis σ α γ * killingFull S σ x (Sum.inr p) := by
      have hk := killingFull_bracket S hx α γ (Sum.inr p); rw [Fintype.sum_sum_type] at hk
      simpa only [hK_inr, mul_zero, sub_self, Finset.sum_const_zero, zero_add] using hk
    have hR : (∑ γ : Fin nG, ∑ R : Idx nP nV, (lambdaFull S x γ (Sum.inl A') *
          projN S x R (Sum.inl B') - lambdaFull S x γ (Sum.inl B') *
          projN S x R (Sum.inl A')) * pderiv R (fun y ↦ killingFull S γ y (Sum.inr p)) x) =
        ∑ γ : Fin nG, ∑ α : Fin nG, lambdaMat S x γ B' * lambdaMat S x α A' *
          ∑ σ : Fin nG, structConst S.basis σ α γ * killingFull S σ x (Sum.inr p) := by
      simp only [Fintype.sum_sum_type, hK_inr, mul_zero, Finset.sum_const_zero, zero_add,
        lambdaFull_inl, projN_inr_inl, ← killingFull_inr]
      have hexp (γ q) : (lambdaMat S x γ A' * -∑ α, killingFull S α x (Sum.inr q) *
          lambdaMat S x α B' - lambdaMat S x γ B' * -∑ α, killingFull S α x (Sum.inr q) *
          lambdaMat S x α A') * pderiv (Sum.inr q) (fun y ↦ killingFull S γ y (Sum.inr p)) x =
        (∑ α, lambdaMat S x γ B' * lambdaMat S x α A' * (killingFull S α x (Sum.inr q) *
          pderiv (Sum.inr q) (fun y ↦ killingFull S γ y (Sum.inr p)) x)) -
        ∑ α, lambdaMat S x α B' * lambdaMat S x γ A' * (killingFull S α x (Sum.inr q) *
          pderiv (Sum.inr q) (fun y ↦ killingFull S γ y (Sum.inr p)) x) := by
        simp only [mul_neg, sub_neg_eq_add, neg_add_eq_sub, sub_mul, Finset.mul_sum,
          Finset.sum_mul]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hexp, Finset.sum_sub_distrib]
      conv_lhs => arg 1; arg 2; ext γ; rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [sum_comm_2_1]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← hbr α γ, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hR]; simp only [Finset.mul_sum]; conv_rhs => rw [sum_comm_2_1]
    rw [neg_eq_iff_add_eq_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun σ _ ↦ by
      simp only [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun γ _ ↦
        Finset.sum_eq_zero fun α _ ↦ by rw [structConst_antisymm S.basis σ α γ]; ring
  · rw [frameStructConst_inl_inr_inl_inr]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Fintype.sum_sum_type]; simp [projN_inr_inr, lambdaFull_inl, lambdaFull_inr, mul_comm]
  · rw [frameStructConst_inl_inr_inr_inl, neg_eq_iff_add_eq_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun γ _ ↦ by
      rw [Fintype.sum_sum_type]; simp [projN_inr_inr, lambdaFull_inl, lambdaFull_inr]; ring
  · simp

private lemma sum_frameStructConst_inl_mul_horizMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (U V W : Idx nP nV) :
    ∑ E', frameStructConst S x a (Sum.inl E') (Sum.inl U) (Sum.inl V) * horizMetric S x W E' =
      (∑ γ, lambdaFull S x γ U * ∑ E', pderiv V (fun y ↦ killingFull S γ y E') x *
          horizMetric S x E' W) -
      ∑ γ, lambdaFull S x γ V * ∑ E', pderiv U (fun y ↦ killingFull S γ y E') x *
          horizMetric S x E' W := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  let dK (γ R) := ∑ E', pderiv R (fun y ↦ killingFull S γ y E') x * horizMetric S x E' W
  have h1 : (∑ E', frameStructConst S x a (Sum.inl E') (Sum.inl U) (Sum.inl V) *
        horizMetric S x W E') =
      ∑ γ, ∑ R, (lambdaFull S x γ U * projN S x R V - lambdaFull S x γ V * projN S x R U) *
        dK γ R := by
    simp_rw [frameStructConst_inl_inl_inl_eq S hx a, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun R _ ↦ ?_)
    simp_rw [mul_assoc]; rw [← Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun E' _ ↦ by rw [horizMetric_symm S hxP W E'])
  have hterm (X Y) : (∑ γ, ∑ R, lambdaFull S x γ X * projN S x R Y * dK γ R) =
      (∑ γ, lambdaFull S x γ X * dK γ Y) -
      ∑ γ, ∑ α, lambdaFull S x γ X * lambdaFull S x α Y * ∑ R, killingFull S α x R * dK γ R := by
    simp only [projN_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, mul_one,
      mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hR (R) : lambdaFull S x γ X * (∑ α, killingFull S α x R * lambdaFull S x α Y) *
          dK γ R = ∑ α, lambdaFull S x γ X * (killingFull S α x R * lambdaFull S x α Y) *
          dK γ R := by
      calc _ = (∑ α, lambdaFull S x γ X * (killingFull S α x R * lambdaFull S x α Y)) * dK γ R :=
            congrArg (· * dK γ R) (Finset.mul_sum ..)
        _ = _ := Finset.sum_mul ..
    simp_rw [hR]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun R _ ↦ by ring
  have hbr : (∑ γ, ∑ α, lambdaFull S x γ U * lambdaFull S x α V *
        ∑ R, killingFull S α x R * dK γ R) -
      (∑ γ, ∑ α, lambdaFull S x γ V * lambdaFull S x α U *
        ∑ R, killingFull S α x R * dK γ R) = 0 := by
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_eq_zero fun γ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hk : (∑ R, killingFull S α x R * dK γ R) - ∑ R, killingFull S γ x R * dK α R = 0 := by
      simp_rw [dK, Finset.mul_sum]; rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      have hE' (E') : (∑ R, killingFull S α x R * (pderiv R (fun y ↦ killingFull S γ y E') x *
            horizMetric S x E' W)) -
          ∑ R, killingFull S γ x R * (pderiv R (fun y ↦ killingFull S α y E') x *
            horizMetric S x E' W) =
          (∑ σ, structConst S.basis σ α γ * killingFull S σ x E') * horizMetric S x E' W := by
        rw [← killingFull_bracket S hx α γ E', Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hE', Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum, killingFull_mul_horizMetric S hx σ W, mul_zero]
    rw [mul_comm (lambdaFull S x α V) (lambdaFull S x γ U), ← mul_sub]
    exact mul_eq_zero_of_right _ hk
  rw [h1]; simp_rw [sub_mul, Finset.sum_sub_distrib, hterm U V, hterm V U]
  linarith

private lemma checkGamma_koszul_horiz (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (A B C : Idx nP nV) :
    2 * ∑ D', checkGamma S x a (Sum.inl D') (Sum.inl A) (Sum.inl B) * horizMetric S x D' C =
      horizDeriv S A (fun y _ ↦ horizMetric S y B C) x a +
      horizDeriv S B (fun y _ ↦ horizMetric S y A C) x a -
      horizDeriv S C (fun y _ ↦ horizMetric S y A B) x a -
      ∑ E', frameStructConst S x a (Sum.inl E') (Sum.inl B) (Sum.inl C) * horizMetric S x A E' -
      ∑ E', frameStructConst S x a (Sum.inl E') (Sum.inl A) (Sum.inl C) * horizMetric S x B E' +
      ∑ E', frameStructConst S x a (Sum.inl E') (Sum.inl A) (Sum.inl B) *
        horizMetric S x C E' := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  let dK := fun γ X Y ↦ ∑ E, pderiv X (fun y ↦ killingFull S γ y E) x * horizMetric S x E Y
  have hc (E) : pderiv C (fun y ↦ horizMetric S y B E) x =
      pderiv C (fun y ↦ horizMetric S y E B) x := pderiv_congr_of_eventuallyEq C (by
    filter_upwards [(isOpen_fullDomain S).mem_nhds hx] with y hy
    exact horizMetric_symm S ((mem_fullDomain S y).mp hy) B E)
  have hdK_eq (γ X Y) : ∑ E, killingFull S γ x E * pderiv X (fun y ↦ horizMetric S y E Y) x =
      -dK γ X Y := eq_neg_of_add_eq_zero_right
    (Finset.sum_add_distrib.symm.trans (pderiv_killingFull_mul_horizMetric S hx γ Y X))
  have hkill (γ X Y) : ∑ R, killingFull S γ x R * pderiv R (fun y ↦ horizMetric S y X Y) x =
      -dK γ X Y - dK γ Y X := by
    have hk := killing_horizMetric S hx γ X Y
    simp_rw [mul_comm (pderiv _ (fun y ↦ horizMetric S y X Y) x)] at hk
    have h2 : (∑ R, horizMetric S x R Y * pderiv X (fun y ↦ killingFull S γ y R) x) = dK γ X Y :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm ..
    have h3 : (∑ R, horizMetric S x X R * pderiv Y (fun y ↦ killingFull S γ y R) x) = dK γ Y X :=
      Finset.sum_congr rfl fun R _ ↦ by rw [horizMetric_symm S hxP X R, mul_comm]
    linarith
  have hLHS : 2 * ∑ D', checkGamma S x a (Sum.inl D') (Sum.inl A) (Sum.inl B) *
        horizMetric S x D' C = horizDeriv S A (fun y _ ↦ horizMetric S y B C) x a +
      pderiv B (fun y ↦ horizMetric S y A C) x - pderiv C (fun y ↦ horizMetric S y A B) x +
      ∑ γ, lambdaFull S x γ A * dK γ B C - ∑ γ, lambdaFull S x γ A * dK γ C B := by
    simp_rw [checkGamma_inl_inl_inl, Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
    have ht (E) : 2 * ∑ D', projN S x E A * horizChristoffel S x D' B E * horizMetric S x D' C =
        projN S x E A * (pderiv B (fun y ↦ horizMetric S y E C) x +
          pderiv E (fun y ↦ horizMetric S y B C) x -
          pderiv C (fun y ↦ horizMetric S y E B) x) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (horizChristoffel S x _ B E),
        sum_horizMetric_mul_horizChristoffel S hx C B E, horizChristoffelLower_def, hc]; ring
    have hexp (X Y) : ∑ E, projN S x E A * pderiv X (fun y ↦ horizMetric S y E Y) x =
        pderiv X (fun y ↦ horizMetric S y A Y) x + ∑ γ, lambdaFull S x γ A * dK γ X Y := by
      simp only [projN_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      rw [Finset.sum_comm, sub_eq_add_neg]; congr 1
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [neg_eq_iff_eq_neg, ← mul_neg, ← hdK_eq γ X Y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hHA : horizDeriv S A (fun y _ ↦ horizMetric S y B C) x a =
        ∑ E, projN S x E A * pderiv E (fun y ↦ horizMetric S y B C) x :=
      horizDeriv_of_indep_group S A (fun y ↦ horizMetric S y B C) x a
    simp_rw [ht, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hexp B C, hexp C B, ← hHA]; ring
  have hHD (U V W) : horizDeriv S U (fun y _ ↦ horizMetric S y V W) x a =
      pderiv U (fun y ↦ horizMetric S y V W) x +
        ∑ γ, lambdaFull S x γ U * (dK γ V W + dK γ W V) := by
    rw [horizDeriv_of_indep_group]; simp only [projN_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    rw [Finset.sum_comm, sub_eq_add_neg]; congr 1
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [neg_eq_iff_eq_neg, ← mul_neg, show -(dK γ V W + dK γ W V) = -dK γ V W - dK γ W V by ring,
      ← hkill γ V W, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hLHS, hHD B A C, hHD C A B,
    sum_frameStructConst_inl_mul_horizMetric S hx a B C A,
    sum_frameStructConst_inl_mul_horizMetric S hx a A C B,
    sum_frameStructConst_inl_mul_horizMetric S hx a A B C]
  simp only [dK, mul_add, Finset.sum_add_distrib]; ring

private lemma sum_checkGamma_inl_inl_inr_mul_horizMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (A' C' : Idx nP nV) (μ : Fin nG) :
    ∑ D' : Idx nP nV, checkGamma S x a (Sum.inl D') (Sum.inl A') (Sum.inr μ) *
        horizMetric S x D' C' =
      -(1 / 2 : ℝ) * ∑ σ : Fin nG, frameStructConst S x a (Sum.inr σ) (Sum.inl A') (Sum.inl C') *
        twistedMetric S.basis (orbitMetric S x) a μ σ := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  simp only [checkGamma_inl_inl_inr, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm_4_231]; simp_rw [frameStructConst_inr_inl_inl]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [show -(1 / 2 : ℝ) * ((-∑ S_idx, ∑ R_idx, projN S x S_idx A' * projN S x R_idx C' *
        twistedMechCurv S x a σ S_idx R_idx) * twistedMetric S.basis (orbitMetric S x) a μ σ) =
      ∑ S_idx, ∑ R_idx, (1 / 2 : ℝ) * (projN S x S_idx A' * projN S x R_idx C' *
        twistedMechCurv S x a σ S_idx R_idx * twistedMetric S.basis (orbitMetric S x) a μ σ) by
    simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum, Finset.sum_mul]]
  refine Finset.sum_congr rfl fun S_idx _ ↦ Finset.sum_congr rfl fun R_idx _ ↦ ?_
  rw [← sum_horizMetricInv_mul_horizMetric S hx R_idx C']
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun D' _ ↦ by rw [horizMetricInv_symm S hxP D' R_idx]; ring

private lemma sum_checkGamma_inl_inr_idx_mul_horizMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (μ : Fin nG) (A' C' : Idx nP nV) :
    ∑ D : Idx nP nV, checkGamma S x a (Sum.inl D) (Sum.inr μ) (Sum.inl A') *
        horizMetric S x D C' =
      -(1 / 2 : ℝ) * ∑ σ : Fin nG, frameStructConst S x a (Sum.inr σ) (Sum.inl A') (Sum.inl C') *
        twistedMetric S.basis (orbitMetric S x) a μ σ :=
  (Finset.sum_congr rfl fun _ _ ↦ by rw [checkGamma_inl_inl_inr_symm]).trans
    (sum_checkGamma_inl_inl_inr_mul_horizMetric S hx a A' C' μ)

private lemma sum_checkGamma_inl_inr_inr_mul_horizMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (μ ν : Fin nG) (C' : Idx nP nV) :
    ∑ D : Idx nP nV, checkGamma S x a (Sum.inl D) (Sum.inr μ) (Sum.inr ν) *
        horizMetric S x D C' = -(1 / 2 : ℝ) * horizDeriv S C'
        (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  calc _ = -(1 / 2 : ℝ) * ∑ B', (∑ D', horizMetricInv S x B' D' * horizMetric S x D' C') *
          horizDeriv S B' (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a := by
        simp only [checkGamma_inl_inr_inr, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun B' _ ↦ Finset.sum_congr rfl fun D' _ ↦ by
          rw [horizMetricInv_symm S hxP D' B']; ring
    _ = _ := by simp_rw [sum_horizMetricInv_mul_horizMetric S hx, sum_projN_mul_horizDeriv S hx]

private lemma sum_checkGamma_inr_inl_inr_mul_twistedMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (A' : Idx nP nV) (ν γ : Fin nG) :
    2 * ∑ ε, checkGamma S x a (Sum.inr ε) (Sum.inl A') (Sum.inr ν) *
        twistedMetric S.basis (orbitMetric S x) a ε γ =
      horizDeriv S A' (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν γ) x a := by
  have hl : (2 * ∑ ε, checkGamma S x a (Sum.inr ε) (Sum.inl A') (Sum.inr ν) *
        twistedMetric S.basis (orbitMetric S x) a ε γ) = ∑ ν', (∑ ε, twistedMetricInv S.basis
          (orbitMetricInv S x) a ε ν' * twistedMetric S.basis (orbitMetric S x) a ε γ) *
        horizDeriv S A' (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b ν ν') x a := by
    simp only [checkGamma_inr_inl_inr, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hl]; simp [sum_twistedMetricInv_mul_twistedMetric_at S hx]

private lemma sum_checkGamma_inr_inr_inl_mul_twistedMetric (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (μ : Fin nG) (B' : Idx nP nV)
    (γ : Fin nG) : 2 * ∑ ε, checkGamma S x a (Sum.inr ε) (Sum.inr μ) (Sum.inl B') *
        twistedMetric S.basis (orbitMetric S x) a ε γ =
      horizDeriv S B' (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ γ) x a :=
  (congrArg (2 * ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [checkGamma_inr_inl_inr_symm])).trans
    (sum_checkGamma_inr_inl_inr_mul_twistedMetric S hx a B' μ γ)

/-- Full nonholonomic Koszul verification across all `BundleIdx` blocks
(`main.tex` lines 604–970). -/
theorem checkGamma_koszul (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (A B C : BundleIdx nP nV nG) :
    2 * ∑ D, checkGamma S x a D A B * nonholonomicMetric S x a D C =
      bundleDeriv S A (fun y b ↦ nonholonomicMetric S y b B C) x a +
      bundleDeriv S B (fun y b ↦ nonholonomicMetric S y b A C) x a -
      bundleDeriv S C (fun y b ↦ nonholonomicMetric S y b A B) x a -
      ∑ E, frameStructConst S x a E B C * nonholonomicMetric S x a A E -
      ∑ E, frameStructConst S x a E A C * nonholonomicMetric S x a B E +
      ∑ E, frameStructConst S x a E A B * nonholonomicMetric S x a C E := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hd : (orbitMetric S x).IsSymm := Matrix.ext fun i j ↦ orbitMetric_symm S hxP j i
  simp_rw [Fintype.sum_sum_type (α₁ := Idx nP nV) (α₂ := Fin nG)]
  rcases A with A' | μ <;> rcases B with B' | ν <;> rcases C with C' | γ <;>
    simp only [nonholonomicMetric_inl_inl, nonholonomicMetric_inl_inr, nonholonomicMetric_inr_inl,
      nonholonomicMetric_inr_inr, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero, add_zero,
      zero_add, bundleDeriv_inl, bundleDeriv_inr, horizDeriv_const, leftField_const,
      leftField_of_indep_group, frameStructConst_inl_left, frameStructConst_inl_right,
      frameStructConst_inl_grp, frameStructConst_inr_inl_inr_grp, frameStructConst_inr_grp_inl,
      frameStructConst_inr_inr_inr]
  · simpa [horizDeriv_of_indep_group] using checkGamma_koszul_horiz S hx a A' B' C'
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [checkGamma_inr_inl_inl_eq_half_frameStructConst,
      (twistedMetric_symm S.basis hd a).apply ε γ]; ring
  · rw [sum_checkGamma_inl_inl_inr_mul_horizMetric S hx a A' C' ν]; ring
  · exact sum_checkGamma_inr_inl_inr_mul_twistedMetric S hx a A' ν γ
  · rw [sum_checkGamma_inl_inr_idx_mul_horizMetric S hx a μ B' C']; ring
  · exact sum_checkGamma_inr_inr_inl_mul_twistedMetric S hx a μ B' γ
  · rw [sum_checkGamma_inl_inr_inr_mul_horizMetric S hx a μ ν C']; ring
  · simp only [checkGamma_inr_inr_inr, orbitGamma_eq_koszul S.basis hd, Finset.mul_sum,
      Finset.sum_mul]
    let F (γ' : Fin nG) : ℝ :=
      leftDeriv S.basis μ (fun b ↦ twistedMetric S.basis (orbitMetric S x) b ν γ') a +
        leftDeriv S.basis ν (fun b ↦ twistedMetric S.basis (orbitMetric S x) b μ γ') a -
        leftDeriv S.basis γ' (fun b ↦ twistedMetric S.basis (orbitMetric S x) b μ ν) a -
        ∑ φ, structConst S.basis φ ν γ' * twistedMetric S.basis (orbitMetric S x) a μ φ -
        ∑ φ, structConst S.basis φ μ γ' * twistedMetric S.basis (orbitMetric S x) a ν φ +
        ∑ φ, structConst S.basis φ μ ν * twistedMetric S.basis (orbitMetric S x) a φ γ'
    have hs (γ' : Fin nG) : (∑ ε, 2 * ((1 / 2 : ℝ) *
          (twistedMetricInv S.basis (orbitMetricInv S x) a ε γ' * F γ') *
          twistedMetric S.basis (orbitMetric S x) a ε γ)) =
        (if γ' = γ then (1 : ℝ) else 0) * F γ' := by
      rw [← sum_twistedMetricInv_mul_twistedMetric_at S hx a γ' γ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_comm]
    change (∑ γ', ∑ ε, 2 * ((1 / 2 : ℝ) *
        (twistedMetricInv S.basis (orbitMetricInv S x) a ε γ' * F γ') *
        twistedMetric S.basis (orbitMetric S x) a ε γ)) = _
    simp only [hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      F, leftField_def]
    congr 1; exact Finset.sum_congr rfl fun φ _ ↦ by
      rw [(twistedMetric_symm S.basis hd a).apply φ γ]

/-! ### 4. Block Koszul corollaries and mixed-table equations (`main.tex` lines 614–907) -/

/-- Block Koszul corollary `(A, B, p)` (`main.tex` lines 614–625). -/
theorem checkGamma_koszul_P_P_V (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (A B : Fin nP) (p : Fin nV) :
    2 * (∑ D : Fin nP, checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inl B)) * horizMetric S x (Sum.inl D) (Sum.inr p) +
        ∑ q : Fin nV, checkGamma S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inl B)) * horizMetric S x (Sum.inr q) (Sum.inr p)) =
      horizDeriv S (Sum.inl A) (fun y _ ↦ horizMetric S y (Sum.inl B) (Sum.inr p)) x a +
      horizDeriv S (Sum.inl B) (fun y _ ↦ horizMetric S y (Sum.inl A) (Sum.inr p)) x a -
      horizDeriv S (Sum.inr p) (fun y _ ↦ horizMetric S y (Sum.inl A) (Sum.inl B)) x a -
      ∑ q : Fin nV, frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl B))
          (Sum.inl (Sum.inr p)) * horizMetric S x (Sum.inl A) (Sum.inr q) -
      ∑ q : Fin nV, frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inr p)) * horizMetric S x (Sum.inl B) (Sum.inr q) +
      ∑ T : Fin nP, frameStructConst S x a (Sum.inl (Sum.inl T)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inl B)) * horizMetric S x (Sum.inr p) (Sum.inl T) +
      ∑ q : Fin nV, frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inl B)) * horizMetric S x (Sum.inr p) (Sum.inr q) := by
  have h := checkGamma_koszul_horiz S hx a (Sum.inl A) (Sum.inl B) (Sum.inr p)
  simp only [Fintype.sum_sum_type, frameStructConst_inl_inl_inl_inr, zero_mul,
    Finset.sum_const_zero, zero_add] at h; linarith

/-- Block Koszul corollary `(A, b, C)` (`main.tex` lines 647–656, line 648 $H_B \to H_b$). -/
theorem checkGamma_koszul_P_V_P (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (A C : Fin nP) (b : Fin nV) :
    2 * (∑ D : Fin nP, checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inr b)) * horizMetric S x (Sum.inl D) (Sum.inl C) +
        ∑ q : Fin nV, checkGamma S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inr b)) * horizMetric S x (Sum.inr q) (Sum.inl C)) =
      horizDeriv S (Sum.inl A) (fun y _ ↦ horizMetric S y (Sum.inr b) (Sum.inl C)) x a +
      horizDeriv S (Sum.inr b) (fun y _ ↦ horizMetric S y (Sum.inl A) (Sum.inl C)) x a -
      horizDeriv S (Sum.inl C) (fun y _ ↦ horizMetric S y (Sum.inl A) (Sum.inr b)) x a -
      ∑ q : Fin nV, frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inr b))
          (Sum.inl (Sum.inl C)) * horizMetric S x (Sum.inl A) (Sum.inr q) -
      ∑ T : Fin nP, frameStructConst S x a (Sum.inl (Sum.inl T)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inl C)) * horizMetric S x (Sum.inr b) (Sum.inl T) -
      ∑ q : Fin nV, frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inl C)) * horizMetric S x (Sum.inr b) (Sum.inr q) +
      ∑ q : Fin nV, frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inr b)) * horizMetric S x (Sum.inl C) (Sum.inr q) := by
  have h := checkGamma_koszul_horiz S hx a (Sum.inl A) (Sum.inr b) (Sum.inl C)
  simp only [Fintype.sum_sum_type, frameStructConst_inl_inl_inr_inl,
    frameStructConst_inl_inl_inl_inr, zero_mul, Finset.sum_const_zero, zero_add] at h; linarith

/-- Simplified $(A, b, \tilde C)$ identity (`main.tex` lines 765, 817, 821). -/
theorem checkGamma_inl_P_V_mul_horizMetric (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (A : Fin nP) (b : Fin nV) (C : Idx nP nV) :
    ∑ D : Idx nP nV, checkGamma S x a (Sum.inl D) (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b)) *
        horizMetric S x D C =
      ∑ E : Idx nP nV, projN S x E (Sum.inl A) * horizChristoffelLower S x (Sum.inr b) E C := by
  simp_rw [checkGamma_inl_inl_inl, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [← sum_horizMetric_mul_horizChristoffel S hx C (Sum.inr b) E, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Block Koszul corollary `(A, b, p)` (`main.tex` lines 774–783). -/
theorem checkGamma_koszul_P_V_V (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (A : Fin nP) (b p : Fin nV) :
    2 * (∑ D : Fin nP, checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inr b)) * horizMetric S x (Sum.inl D) (Sum.inr p) +
        ∑ q : Fin nV, checkGamma S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inr b)) * horizMetric S x (Sum.inr q) (Sum.inr p)) =
      horizDeriv S (Sum.inl A) (fun y _ ↦ horizMetric S y (Sum.inr b) (Sum.inr p)) x a +
      horizDeriv S (Sum.inr b) (fun y _ ↦ horizMetric S y (Sum.inl A) (Sum.inr p)) x a -
      horizDeriv S (Sum.inr p) (fun y _ ↦ horizMetric S y (Sum.inl A) (Sum.inr b)) x a -
      ∑ q : Fin nV, frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inr p)) * horizMetric S x (Sum.inr b) (Sum.inr q) +
      ∑ q : Fin nV, frameStructConst S x a (Sum.inl (Sum.inr q)) (Sum.inl (Sum.inl A))
          (Sum.inl (Sum.inr b)) * horizMetric S x (Sum.inr p) (Sum.inr q) := by
  have h := checkGamma_koszul_horiz S hx a (Sum.inl A) (Sum.inr b) (Sum.inr p)
  simp only [Fintype.sum_sum_type, frameStructConst_inl_inl_inr_inr,
    frameStructConst_inl_inr_inr_inr, frameStructConst_inl_inl_inl_inr, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add] at h; linarith

/-- Mixed-table equation 1 (`main.tex` line 880): $(a, \nu, C)$. -/
theorem checkGamma_koszul_mixed1 (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (c : Fin nV) (ν : Fin nG) (C : Fin nP) :
    ∑ D, checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inl (Sum.inr c)) (Sum.inr ν) *
        horizMetric S x (Sum.inl D) (Sum.inl C) + ∑ p, checkGamma S x a (Sum.inl (Sum.inr p))
        (Sum.inl (Sum.inr c)) (Sum.inr ν) * horizMetric S x (Sum.inr p) (Sum.inl C) =
      -(1 / 2 : ℝ) * ∑ μ, frameStructConst S x a (Sum.inr μ) (Sum.inl (Sum.inr c))
        (Sum.inl (Sum.inl C)) * twistedMetric S.basis (orbitMetric S x) a ν μ := by
  simpa only [Fintype.sum_sum_type] using sum_checkGamma_inl_inl_inr_mul_horizMetric S hx a _ _ ν

/-- Mixed-table equation 2 (`main.tex` line 883, correcting `a`/`A` typos to $(A, \mu, b)$). -/
theorem checkGamma_koszul_mixed2 (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (A : Fin nP) (μ : Fin nG) (b : Fin nV) :
    ∑ D, checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inl (Sum.inl A)) (Sum.inr μ) *
        horizMetric S x (Sum.inl D) (Sum.inr b) + ∑ p, checkGamma S x a (Sum.inl (Sum.inr p))
        (Sum.inl (Sum.inl A)) (Sum.inr μ) * horizMetric S x (Sum.inr p) (Sum.inr b) =
      -(1 / 2 : ℝ) * ∑ ε, frameStructConst S x a (Sum.inr ε) (Sum.inl (Sum.inl A))
        (Sum.inl (Sum.inr b)) * twistedMetric S.basis (orbitMetric S x) a μ ε := by
  simpa only [Fintype.sum_sum_type] using sum_checkGamma_inl_inl_inr_mul_horizMetric S hx a _ _ μ

/-- Mixed-table equation 3 (`main.tex` line 886): $(a, \nu, b)$. -/
theorem checkGamma_koszul_mixed3 (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (c b : Fin nV) (ν : Fin nG) :
    ∑ D, checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inl (Sum.inr c)) (Sum.inr ν) *
        horizMetric S x (Sum.inl D) (Sum.inr b) + ∑ p, checkGamma S x a (Sum.inl (Sum.inr p))
        (Sum.inl (Sum.inr c)) (Sum.inr ν) * horizMetric S x (Sum.inr p) (Sum.inr b) =
      -(1 / 2 : ℝ) * ∑ μ, frameStructConst S x a (Sum.inr μ) (Sum.inl (Sum.inr c))
        (Sum.inl (Sum.inr b)) * twistedMetric S.basis (orbitMetric S x) a ν μ := by
  simpa only [Fintype.sum_sum_type] using sum_checkGamma_inl_inl_inr_mul_horizMetric S hx a _ _ ν

/-- Mixed-table equation 4 (`main.tex` line 889): $(\mu, b, a)$. -/
theorem checkGamma_koszul_mixed4 (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (μ : Fin nG) (b c : Fin nV) :
    ∑ D, checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inr μ) (Sum.inl (Sum.inr b)) *
        horizMetric S x (Sum.inl D) (Sum.inr c) + ∑ p, checkGamma S x a (Sum.inl (Sum.inr p))
        (Sum.inr μ) (Sum.inl (Sum.inr b)) * horizMetric S x (Sum.inr p) (Sum.inr c) =
      -(1 / 2 : ℝ) * ∑ α, frameStructConst S x a (Sum.inr α) (Sum.inl (Sum.inr b))
        (Sum.inl (Sum.inr c)) * twistedMetric S.basis (orbitMetric S x) a μ α := by
  simpa only [Fintype.sum_sum_type] using sum_checkGamma_inl_inr_idx_mul_horizMetric S hx a μ _ _

/-- Mixed-table equation 5 (`main.tex` line 892): $(\mu, b, C)$. -/
theorem checkGamma_koszul_mixed5 (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (μ : Fin nG) (b : Fin nV) (C : Fin nP) :
    ∑ D, checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inr μ) (Sum.inl (Sum.inr b)) *
        horizMetric S x (Sum.inl D) (Sum.inl C) + ∑ p, checkGamma S x a (Sum.inl (Sum.inr p))
        (Sum.inr μ) (Sum.inl (Sum.inr b)) * horizMetric S x (Sum.inr p) (Sum.inl C) =
      -(1 / 2 : ℝ) * ∑ α, frameStructConst S x a (Sum.inr α) (Sum.inl (Sum.inr b))
        (Sum.inl (Sum.inl C)) * twistedMetric S.basis (orbitMetric S x) a μ α := by
  simpa only [Fintype.sum_sum_type] using sum_checkGamma_inl_inr_idx_mul_horizMetric S hx a μ _ _

/-- Mixed-table equation 6 (`main.tex` line 895): $(\mu, B, C)$. -/
theorem checkGamma_koszul_mixed6 (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (μ : Fin nG) (B C : Fin nP) :
    ∑ D, checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inr μ) (Sum.inl (Sum.inl B)) *
        horizMetric S x (Sum.inl D) (Sum.inl C) + ∑ p, checkGamma S x a (Sum.inl (Sum.inr p))
        (Sum.inr μ) (Sum.inl (Sum.inl B)) * horizMetric S x (Sum.inr p) (Sum.inl C) =
      -(1 / 2 : ℝ) * ∑ α, frameStructConst S x a (Sum.inr α) (Sum.inl (Sum.inl B))
        (Sum.inl (Sum.inl C)) * twistedMetric S.basis (orbitMetric S x) a μ α := by
  simpa only [Fintype.sum_sum_type] using sum_checkGamma_inl_inr_idx_mul_horizMetric S hx a μ _ _

/-- Mixed-table equation 7 (`main.tex` line 898): $(\mu, B, b)$. -/
theorem checkGamma_koszul_mixed7 (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (μ : Fin nG) (B : Fin nP) (b : Fin nV) :
    ∑ D, checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inr μ) (Sum.inl (Sum.inl B)) *
        horizMetric S x (Sum.inl D) (Sum.inr b) + ∑ p, checkGamma S x a (Sum.inl (Sum.inr p))
        (Sum.inr μ) (Sum.inl (Sum.inl B)) * horizMetric S x (Sum.inr p) (Sum.inr b) =
      -(1 / 2 : ℝ) * ∑ α, frameStructConst S x a (Sum.inr α) (Sum.inl (Sum.inl B))
        (Sum.inl (Sum.inr b)) * twistedMetric S.basis (orbitMetric S x) a μ α := by
  simpa only [Fintype.sum_sum_type] using sum_checkGamma_inl_inr_idx_mul_horizMetric S hx a μ _ _

/-- Mixed-table equation 8 (`main.tex` line 901): $(\mu, \nu, b)$. -/
theorem checkGamma_koszul_mixed8 (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (μ ν : Fin nG) (b : Fin nV) :
    ∑ D, checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inr μ) (Sum.inr ν) *
        horizMetric S x (Sum.inl D) (Sum.inr b) + ∑ p, checkGamma S x a (Sum.inl (Sum.inr p))
        (Sum.inr μ) (Sum.inr ν) * horizMetric S x (Sum.inr p) (Sum.inr b) =
      -(1 / 2 : ℝ) * horizDeriv S (Sum.inr b)
        (fun y b' ↦ twistedMetric S.basis (orbitMetric S y) b' μ ν) x a := by
  simpa only [Fintype.sum_sum_type] using sum_checkGamma_inl_inr_inr_mul_horizMetric S hx a μ ν _

/-- Mixed-table equation 9 (`main.tex` line 904): $(A, \mu, C)$. -/
theorem checkGamma_koszul_mixed9 (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (A C : Fin nP) (μ : Fin nG) :
    ∑ D, checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inl (Sum.inl A)) (Sum.inr μ) *
        horizMetric S x (Sum.inl D) (Sum.inl C) + ∑ p, checkGamma S x a (Sum.inl (Sum.inr p))
        (Sum.inl (Sum.inl A)) (Sum.inr μ) * horizMetric S x (Sum.inr p) (Sum.inl C) =
      -(1 / 2 : ℝ) * ∑ ε, frameStructConst S x a (Sum.inr ε) (Sum.inl (Sum.inl A))
        (Sum.inl (Sum.inl C)) * twistedMetric S.basis (orbitMetric S x) a μ ε := by
  simpa only [Fintype.sum_sum_type] using sum_checkGamma_inl_inl_inr_mul_horizMetric S hx a _ _ μ

/-- Mixed-table equation 10 (`main.tex` line 907): $(\mu, \nu, C)$. -/
theorem checkGamma_koszul_mixed10 (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (μ ν : Fin nG) (C : Fin nP) :
    ∑ D, checkGamma S x a (Sum.inl (Sum.inl D)) (Sum.inr μ) (Sum.inr ν) *
        horizMetric S x (Sum.inl D) (Sum.inl C) + ∑ p, checkGamma S x a (Sum.inl (Sum.inr p))
        (Sum.inr μ) (Sum.inr ν) * horizMetric S x (Sum.inr p) (Sum.inl C) =
      -(1 / 2 : ℝ) * horizDeriv S (Sum.inl C)
        (fun y b' ↦ twistedMetric S.basis (orbitMetric S y) b' μ ν) x a := by
  simpa only [Fintype.sum_sum_type] using sum_checkGamma_inl_inr_inr_mul_horizMetric S hx a μ ν _

/-! ### 5. Trace and unimodular divergence identities -/

/-- Horizontal trace of the mixed Christoffel symbols vanishes on `fullDomain S`:
$\sum_{\tilde D} \check\Gamma^{\tilde D}_{\tilde D \alpha} = 0$. -/
theorem sum_checkGamma_inl_diag_inr_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (α : Fin nG) :
    ∑ D : Idx nP nV, checkGamma S x a (Sum.inl D) (Sum.inl D) (Sum.inr α) = 0 := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  simp_rw [checkGamma_inl_inl_inr, ← Finset.mul_sum]; rw [mul_eq_zero]; right
  rw [sum_comm_4_231]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
  simp only [← Finset.sum_mul, sum_projN_mul_horizMetricInv S hx,
    sum_symm_mul_antisymm_eq_zero (horizMetricInv_symm S hxP) (twistedMechCurv_antisymm S x a σ),
    zero_mul]

/-- Vertical trace of the purely vertical Christoffel symbols vanishes on `fullDomain S`:
$\sum_\mu \check\Gamma^\mu_{\mu\beta} = 0$. -/
theorem sum_checkGamma_inr_diag_inr_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (β : Fin nG) :
    ∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr μ) (Sum.inr β) = 0 := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hd : (orbitMetric S x).IsSymm := by ext i j; exact orbitMetric_symm S hxP j i
  have hdInv : (orbitMetricInv S x).IsSymm := by ext i j; exact orbitMetricInv_symm S hxP j i
  simp_rw [checkGamma_inr_inr_inr]
  exact sum_orbitGamma_diag_eq_zero S.basis hd hdInv (orbitMetricInv_mul_orbitMetric S hxP) a β

/-- Vertical trace of the mixed vertical–horizontal Christoffel symbols equals
$\frac12 \sigma_{\tilde C}$ for unimodular `G`:
$\sum_\mu \check\Gamma^\mu_{\mu \tilde C} = \frac12 \sigma_{\tilde C}$. -/
theorem sum_checkGamma_inr_diag_inl (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (a : G) (C : Idx nP nV) :
    ∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inr μ) (Sum.inl C) =
      (1 / 2 : ℝ) * sigmaDeriv S x C := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hd : (orbitMetric S x).IsSymm := Matrix.ext fun i j ↦ orbitMetric_symm S hxP j i
  have hdInv : (orbitMetricInv S x).IsSymm := Matrix.ext fun i j ↦ orbitMetricInv_symm S hxP j i
  have htr (α : Fin nG) : ∑ μ, ∑ ν, ∑ φ, twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
      (structConst S.basis φ α μ * twistedMetric S.basis (orbitMetric S x) a φ ν) = 0 := by
    have hs (μ φ : Fin nG) : (∑ ν, twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
        (structConst S.basis φ α μ * twistedMetric S.basis (orbitMetric S x) a φ ν)) =
        (if μ = φ then (1 : ℝ) else 0) * structConst S.basis φ α μ := by
      rw [← sum_twistedMetricInv_mul_twistedMetric S.basis
        (orbitMetricInv_mul_orbitMetric S hxP) a μ φ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ν _ ↦ by
        rw [(twistedMetric_symm S.basis hd a).apply φ ν]; ring
    conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
    simp_rw [hs]; simp [sum_structConst_diag_eq_zero]
  have hleft (α : Fin nG) : ∑ μ, ∑ ν, twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
      leftDeriv S.basis α (fun b ↦ twistedMetric S.basis (orbitMetric S x) b μ ν) a = 0 := by
    simp_rw [leftDeriv_twistedMetric, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [show (∑ μ, ∑ ν, ∑ φ, twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
          (structConst S.basis φ α ν * twistedMetric S.basis (orbitMetric S x) a μ φ)) =
        ∑ μ, ∑ ν, ∑ φ, twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
          (structConst S.basis φ α μ * twistedMetric S.basis (orbitMetric S x) a φ ν) from
      Finset.sum_comm.trans (Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
        Finset.sum_congr rfl fun φ _ ↦ by rw [(twistedMetricInv_symm S.basis hdInv a).apply ν μ,
          (twistedMetric_symm S.basis hd a).apply φ ν]), htr α, add_zero]
  have hp (T : Idx nP nV) : ∑ μ, ∑ ν, twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
      pderiv T (fun y ↦ twistedMetric S.basis (orbitMetric S y) a μ ν) x = sigmaDeriv S x T := by
    simp_rw [pderiv_twistedMetric_coord S hx T a, Finset.mul_sum]; rw [sum_comm_2_2]
    have hs (μ' ν') : (∑ μ, ∑ ν, twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
        (adMatrix S.basis a μ' μ * adMatrix S.basis a ν' ν *
          pderiv T (fun y ↦ orbitMetric S y μ' ν') x)) =
        orbitMetricInv S x μ' ν' * pderiv T (fun y ↦ orbitMetric S y μ' ν') x := by
      rw [← sum_adMatrix_mul_twistedMetricInv_mul_adMatrix S.basis (orbitMetricInv S x) a μ' ν']
      simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hs, sigmaDeriv_eq_sum_orbitMetricInv_pderiv S hx T]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ' _ ↦ Finset.sum_congr rfl fun ν' _ ↦ by
      rw [orbitMetricInv_symm S hxP ν' μ']
  simp_rw [checkGamma_inr_inr_inl, ← Finset.mul_sum]; congr 1
  simp_rw [horizDeriv_def, Finset.mul_sum]
  rw [sum_comm_2_1, show (∑ T, ∑ μ, ∑ ν, twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
        (projN S x T C * (pderiv T (fun y ↦ twistedMetric S.basis (orbitMetric S y) a μ ν) x -
          ∑ α, twistedMechConn S x a α T *
            leftField S α (fun y b ↦ twistedMetric S.basis (orbitMetric S y) b μ ν) x a))) =
      ∑ T, projN S x T C * (sigmaDeriv S x T - ∑ α, twistedMechConn S x a α T *
        ∑ μ, ∑ ν, twistedMetricInv S.basis (orbitMetricInv S x) a μ ν *
          leftDeriv S.basis α (fun b ↦ twistedMetric S.basis (orbitMetric S x) b μ ν) a) by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← hp T]; simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [sum_comm_2_1]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by rw [leftField_def]; ring]
  simp_rw [hleft, mul_zero, Finset.sum_const_zero, sub_zero, sum_projN_mul_sigmaDeriv S hx]

/-- Trace form $\sum_\mu \check\Gamma^\mu_{\tilde C \mu} = \frac12 \sigma_{\tilde C}$
for unimodular `G`. -/
theorem sum_checkGamma_inr_inl_diag_eq (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (a : G) (C : Idx nP nV) :
    ∑ μ : Fin nG, checkGamma S x a (Sum.inr μ) (Sum.inl C) (Sum.inr μ) =
      (1 / 2 : ℝ) * sigmaDeriv S x C := by
  simp_rw [checkGamma_inr_inl_inr_symm]; exact sum_checkGamma_inr_diag_inl S hx a C

/-- Inverse-metric contraction of $\check\Gamma^\alpha_{\tilde A \tilde C}$ vanishes on
`fullDomain S`. -/
theorem sum_horizMetricInv_mul_checkGamma_inr_eq_zero (S : GaugeSlice I_G G nP nV nG)
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) (α : Fin nG) :
    ∑ A : Idx nP nV, ∑ C : Idx nP nV,
      horizMetricInv S x A C * checkGamma S x a (Sum.inr α) (Sum.inl A) (Sum.inl C) = 0 :=
  sum_symm_mul_antisymm_eq_zero (horizMetricInv_symm S ((mem_fullDomain S x).mp hx))
    (checkGamma_inr_inl_inl_antisymm S x a α)

/-- Diagonal trace of the all-horizontal nonholonomic Christoffel symbols equals the horizontal
Christoffel trace: $\sum_{\tilde P} \check\Gamma^{\tilde P}_{\tilde P \tilde C} =
\sum_{\tilde E} {}^{\mathrm H}\Gamma^{\tilde E}_{\tilde C \tilde E}$. -/
theorem sum_checkGamma_inl_diag_inl (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (C : Idx nP nV) :
    ∑ P : Idx nP nV, checkGamma S x a (Sum.inl P) (Sum.inl P) (Sum.inl C) =
      ∑ E : Idx nP nV, horizChristoffel S x E C E := by
  simp_rw [checkGamma_inl_inl_inl]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun E _ ↦ sum_projN_mul_horizChristoffel S hx E C E

/-- Unimodular left-invariant divergence of $\check\Gamma^\alpha_{\tilde A \tilde B}$ vanishes on
`fullDomain S`: $\sum_\alpha L_\alpha \check\Gamma^\alpha_{\tilde A \tilde B} = 0$. -/
theorem sum_leftField_checkGamma_inr_inl_inl_eq_zero
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S)
    (a : G) (A B : Idx nP nV) :
    ∑ α : Fin nG,
      leftField S α (fun y b ↦ checkGamma S y b (Sum.inr α) (Sum.inl A) (Sum.inl B)) x a = 0 := by
  have hm (α S_idx R_idx) :=
    (contMDiff_twistedMechCurv S hx α S_idx R_idx).mdifferentiable (by simp) a
  have hs (α S_idx) : MDifferentiableAt I_G 𝓘(ℝ) (fun b ↦ ∑ R_idx,
      (projN S x S_idx A * projN S x R_idx B) * twistedMechCurv S x b α S_idx R_idx) a :=
    mdiffAt_sum Finset.univ fun R_idx _ ↦ mdifferentiableAt_const.mul (hm α S_idx R_idx)
  have hL (α) : leftField S α (fun y b ↦ checkGamma S y b (Sum.inr α) (Sum.inl A) (Sum.inl B)) x a
      = -(1 / 2 : ℝ) * ∑ S_idx, ∑ R_idx, projN S x S_idx A * projN S x R_idx B *
        leftDeriv S.basis α (fun b ↦ twistedMechCurv S x b α S_idx R_idx) a := by
    rw [leftField_def, show (fun b ↦ checkGamma S x b (Sum.inr α) (Sum.inl A) (Sum.inl B)) =
        fun b ↦ -(1 / 2 : ℝ) * ∑ S_idx, ∑ R_idx,
          (projN S x S_idx A * projN S x R_idx B) * twistedMechCurv S x b α S_idx R_idx from
        funext fun b ↦ checkGamma_inr_inl_inl ..,
      leftDeriv_const_mul S.basis α _ (mdiffAt_sum Finset.univ fun S_idx _ ↦ hs α S_idx),
      leftDeriv_sum Finset.univ S.basis α fun S_idx _ ↦ hs α S_idx]
    exact congrArg _ (Finset.sum_congr rfl fun S_idx _ ↦ (leftDeriv_sum Finset.univ S.basis α
      fun R_idx _ ↦ mdifferentiableAt_const.mul (hm α S_idx R_idx)).trans
        (Finset.sum_congr rfl fun R_idx _ ↦ leftDeriv_const_mul S.basis α _ (hm α S_idx R_idx)))
  simp_rw [hL, ← Finset.mul_sum]; rw [mul_eq_zero]; right; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun S_idx _ ↦ Finset.sum_comm.trans (Finset.sum_eq_zero fun R_idx _ ↦
    by simp_rw [← Finset.mul_sum, sum_leftDeriv_twistedMechCurv_eq_zero S hx a S_idx R_idx,
      mul_zero])

/-! ### 6. Coordinate, group, and joint regularity of `checkGamma` -/

/-- Joint $C^2$ regularity of `checkGamma` on `fullDomain S ×ˢ Set.univ`. -/
theorem contMDiffAt_checkGamma_two (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (D A B : BundleIdx nP nV nG) :
    ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2
      (fun p : CoordSpace nP nV × G ↦ checkGamma S p.1 p.2 D A B) (x, a) := by
  have pc {φ} (hφ : ContDiffOn ℝ 2 φ (fullDomain S)) := contMDiffAt_prod_coord S hφ hx a
  have h1 (D' A' : Idx nP nV) (ν : Fin nG) : ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G)
      𝓘(ℝ) 2 (fun p ↦ checkGamma S p.1 p.2 (Sum.inl D') (Sum.inl A') (Sum.inr ν)) (x, a) := by
    simp_rw [checkGamma_inl_inl_inr]
    exact contMDiffAt_const.mul (ContMDiffAt.sum (t := Finset.univ) fun S_idx _ ↦
      ContMDiffAt.sum (t := Finset.univ) fun R_idx _ ↦ ContMDiffAt.sum (t := Finset.univ)
        fun σ _ ↦ (((pc (contDiffOn_projN_entry S S_idx A')).mul
          (pc (contDiffOn_horizMetricInv_entry S D' R_idx))).mul
          (contMDiffAt_twistedMechCurv S hx a σ S_idx R_idx)).mul
          (contMDiffAt_twistedMetric S hx a ν σ))
  have h2 (ε : Fin nG) (A' : Idx nP nV) (ν : Fin nG) :
      ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 2 (fun p : CoordSpace nP nV × G ↦
        checkGamma S p.1 p.2 (Sum.inr ε) (Sum.inl A') (Sum.inr ν)) (x, a) := by
    simp_rw [checkGamma_inr_inl_inr]
    exact contMDiffAt_const.mul (ContMDiffAt.sum (t := Finset.univ) fun γ _ ↦
      (contMDiffAt_twistedMetricInv S hx a ε γ).mul
        (contMDiffAt_horizDeriv_twistedMetric S hx a A' ν γ))
  rcases D with D' | ε <;> rcases A with A' | μ <;> rcases B with B' | ν
  · simp_rw [checkGamma_inl_inl_inl]; exact ContMDiffAt.sum (t := Finset.univ) fun E _ ↦
      (pc (contDiffOn_projN_entry S E A')).mul (pc (contDiffOn_horizChristoffel S D' B' E))
  · exact h1 D' A' ν
  · simp_rw [← checkGamma_inl_inl_inr_symm]; exact h1 D' B' μ
  · simp_rw [checkGamma_inl_inr_inr]
    exact contMDiffAt_const.mul (ContMDiffAt.sum (t := Finset.univ) fun B' _ ↦
      (pc (contDiffOn_horizMetricInv_entry S D' B')).mul
        (contMDiffAt_horizDeriv_twistedMetric S hx a B' μ ν))
  · simp_rw [checkGamma_inr_inl_inl]
    exact contMDiffAt_const.mul (ContMDiffAt.sum (t := Finset.univ) fun S_idx _ ↦
      ContMDiffAt.sum (t := Finset.univ) fun R_idx _ ↦
        ((pc (contDiffOn_projN_entry S S_idx A')).mul
          (pc (contDiffOn_projN_entry S R_idx B'))).mul
          (contMDiffAt_twistedMechCurv S hx a ε S_idx R_idx))
  · exact h2 ε A' ν
  · simp_rw [← checkGamma_inr_inl_inr_symm]; exact h2 ε B' μ
  · simp_rw [checkGamma_inr_inr_inr, orbitGamma_def]
    exact contMDiffAt_const.mul (ContMDiffAt.sum (t := Finset.univ) fun γ _ ↦
      (contMDiffAt_twistedMetricInv S hx a ε γ).mul (ContMDiffAt.sum (t := Finset.univ) fun φ _ ↦
        ((contMDiffAt_const.mul (contMDiffAt_twistedMetric S hx a φ γ)).sub
          (contMDiffAt_const.mul (contMDiffAt_twistedMetric S hx a μ φ))).sub
          (contMDiffAt_const.mul (contMDiffAt_twistedMetric S hx a ν φ))))

/-- Joint $C^1$ regularity of `checkGamma` on `fullDomain S ×ˢ Set.univ`. -/
theorem contMDiffAt_checkGamma (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (a : G) (D A B : BundleIdx nP nV nG) :
    ContMDiffAt (𝓘(ℝ, CoordSpace nP nV).prod I_G) 𝓘(ℝ) 1
      (fun p : CoordSpace nP nV × G ↦ checkGamma S p.1 p.2 D A B) (x, a) :=
  (contMDiffAt_checkGamma_two S hx a D A B).of_le (by norm_num)

/-- Coordinate $C^2$ regularity of `checkGamma` on `fullDomain S` for fixed `a : G`. -/
theorem contDiffOn_checkGamma_two (S : GaugeSlice I_G G nP nV nG) (a : G)
    (D A B : BundleIdx nP nV nG) :
    ContDiffOn ℝ 2 (fun x ↦ checkGamma S x a D A B) (fullDomain S) :=
  fun _ hx ↦ (((contMDiffAt_checkGamma_two S hx a D A B).comp_of_eq (x := _)
    (contMDiffAt_id.prodMk contMDiffAt_const) rfl).contDiffAt).contDiffWithinAt

/-- Coordinate $C^1$ regularity of `checkGamma` on `fullDomain S` for fixed `a : G`. -/
theorem contDiffOn_checkGamma (S : GaugeSlice I_G G nP nV nG) (a : G)
    (D A B : BundleIdx nP nV nG) :
    ContDiffOn ℝ 1 (fun x ↦ checkGamma S x a D A B) (fullDomain S) :=
  (contDiffOn_checkGamma_two S a D A B).of_le (by norm_num)

/-- Group $C^\infty$ regularity of `checkGamma` for fixed coordinate `x ∈ fullDomain S`. -/
theorem contMDiff_checkGamma (S : GaugeSlice I_G G nP nV nG) {x : CoordSpace nP nV}
    (hx : x ∈ fullDomain S) (D A B : BundleIdx nP nV nG) :
    ContMDiff I_G 𝓘(ℝ) ∞ (fun a ↦ checkGamma S x a D A B) := by
  have h1 (D' A' : Idx nP nV) (ν : Fin nG) : ContMDiff I_G 𝓘(ℝ) ∞
      (fun a ↦ checkGamma S x a (Sum.inl D') (Sum.inl A') (Sum.inr ν)) := by
    simp_rw [checkGamma_inl_inl_inr]
    exact contMDiff_const.mul (ContMDiff.sum fun S_idx _ ↦ ContMDiff.sum fun R_idx _ ↦
      ContMDiff.sum fun σ _ ↦ ((contMDiff_const.mul
        (contMDiff_twistedMechCurv S hx σ S_idx R_idx)).mul (contMDiff_twistedMetric S x ν σ)))
  have h2 (ε : Fin nG) (A' : Idx nP nV) (ν : Fin nG) : ContMDiff I_G 𝓘(ℝ) ∞
      (fun a ↦ checkGamma S x a (Sum.inr ε) (Sum.inl A') (Sum.inr ν)) := by
    simp_rw [checkGamma_inr_inl_inr]
    exact contMDiff_const.mul (ContMDiff.sum fun γ _ ↦
      (contMDiff_twistedMetricInv_entry S.basis (orbitMetricInv S x) ε γ).mul
        (contMDiff_horizDeriv_twistedMetric S hx A' ν γ))
  rcases D with D' | ε <;> rcases A with A' | μ <;> rcases B with B' | ν
  · simp_rw [checkGamma_inl_inl_inl]; exact contMDiff_const
  · exact h1 D' A' ν
  · simp_rw [← checkGamma_inl_inl_inr_symm]; exact h1 D' B' μ
  · simp_rw [checkGamma_inl_inr_inr]; exact contMDiff_const.mul (ContMDiff.sum fun B' _ ↦
      contMDiff_const.mul (contMDiff_horizDeriv_twistedMetric S hx B' μ ν))
  · simp_rw [checkGamma_inr_inl_inl]
    exact contMDiff_const.mul (ContMDiff.sum fun S_idx _ ↦ ContMDiff.sum fun R_idx _ ↦
      contMDiff_const.mul (contMDiff_twistedMechCurv S hx ε S_idx R_idx))
  · exact h2 ε A' ν
  · simp_rw [← checkGamma_inr_inl_inr_symm]; exact h2 ε B' μ
  · simp_rw [checkGamma_inr_inr_inr]
    exact contMDiff_orbitGamma S.basis (orbitMetric S x) (orbitMetricInv S x) ε μ ν

end NonholonomicChristoffel

end Papers.arxiv_2302_06095

end
