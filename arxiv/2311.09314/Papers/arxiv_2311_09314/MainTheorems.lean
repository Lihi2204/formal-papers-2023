module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Chiara Damiolini, Christopher
   Eur, Daoji Huang, Shiyue Li, "Multimatroids and Rational Curves with Cyclic Action",
   arXiv:2311.09314, https://arxiv.org/abs/2311.09314v2, DOI:
   https://doi.org/10.1093/imrn/rnae069. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09314.ColoredNormalComplex
public import Papers.arxiv_2311_09314.ColoredCubical
public import Papers.arxiv_2311_09314.HallRadoMixedVolume
public import Papers.arxiv_2311_09314.MultimatroidSpace

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Proofs of Main Theorems (Theorem B, Alternative Formulation, and Theorem A)

Formalizes Sections 5.1–5.3 of Clader, Damiolini, Eur, Huang, and Li, *Multimatroids and Rational
Curves with Cyclic Action* (`arXiv:2311.09314`, compiled source `CDEHLV2.tex`), proved under
standard Lean axioms:

- **Polynomial identity on nonempty open sets**: `mvPolynomial_eq_zero_of_eval_eq_zero_on_isOpen`,
  `mvPolynomial_eq_of_eval_eq_on_isOpen`.
- **Degree polynomials**: `prod_hClass_mem_piece`, `sum_smul_hClass_pow_mem_piece`, `degPolyH`,
  `eval_degPolyH`, `degPolyRk`, `eval_degPolyRk_eq_eval_degPolyH`,
  `eval_degPolyRk_eq_coloredDeg_divisorClass_pow`.
- **Theorem B (`thm:B`, `thm:multimatroid_integral`) & Theorem 5.7 (`thm:h-integrals-v2`)**:
  `degPolyRk_eq_volPolyRk`, `coloredDeg_realMultimatroid_eq_volIPCComb`,
  `coloredDeg_realMultimatroid_eq_volIPCNpi`, `coloredDeg_multimatroid_eq_volIPCNpi`,
  `thm_multimatroid_integral_iff_degPolyH_eq_volPoly`, `degPolyH_eq_volPoly`.
- **Theorem A (`thm:h-integrals`)**: `transversals_comp_perm`,
  `coloredDeg_prod_hClass_eq_card_transversals`, plus explicit non-vacuity witnesses on
  `Bool × Fin 2 → Fin 2` (`thmB_crossingRank_and_cubicalFiveFourSix_witness`,
  `thmB_nonPseudoCubical_witness`, `thmA_antidiagonal_witness`).
-/

public section

namespace Papers.arxiv_2311_09314

open Multimatroid SimplicialFan

/-! ### 1. Polynomial Identity Lemma on Nonempty Open Subsets -/

section MvPolynomialOpen

/-- A multivariate real polynomial vanishing on a nonempty open subset of `α → ℝ` is zero. -/
theorem mvPolynomial_eq_zero_of_eval_eq_zero_on_isOpen {α : Type*} [Finite α]
    {U : Set (α → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {P : MvPolynomial α ℝ} (hP : ∀ x ∈ U, MvPolynomial.eval x P = 0) :
    P = 0 := by
  let _ := Fintype.ofFinite α
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  refine MvPolynomial.funext_set (fun i ↦ Metric.ball (x₀ i) δ) (fun i ↦ ?_) fun x hx ↦ ?_
  · rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  · have hx_ball : x ∈ Metric.ball x₀ δ := by
      rw [ball_pi x₀ hδ]
      exact hx
    rw [hP x (hball hx_ball), map_zero]

/-- Two multivariate real polynomials agreeing on a nonempty open subset of `α → ℝ` are equal. -/
theorem mvPolynomial_eq_of_eval_eq_on_isOpen {α : Type*} [Finite α]
    {U : Set (α → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {P Q : MvPolynomial α ℝ} (hPQ : ∀ x ∈ U, MvPolynomial.eval x P = MvPolynomial.eval x Q) :
    P = Q :=
  sub_eq_zero.mp (mvPolynomial_eq_zero_of_eval_eq_zero_on_isOpen hU_open hU_ne fun x hx ↦ by
    rw [map_sub, hPQ x hx, sub_self])

end MvPolynomialOpen

/-! ### 2. Degree Polynomials `degPolyH` and `degPolyRk` -/

section DegreePolynomials

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- Any `k`-fold product of `hClass` generators belongs to the degree-`k` Chow piece. -/
theorem prod_hClass_mem_piece (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {k : ℕ} (S : Fin k → ColoredFinset π) :
    (∏ i : Fin k, hClass π hfib (S i)) ∈ (coloredFan π hfib).piece k := by
  induction k with
  | zero =>
    simpa using (SetLike.GradedOne.one_mem : (1 : (coloredFan π hfib).ChowRing) ∈ _)
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    simpa [add_comm] using SetLike.GradedMul.mul_mem
      (hClass_mem_piece_one π hfib (S 0)) (ih (fun j ↦ S j.succ))

/-- Any `k`-th power of a linear combination of `hClass` generators belongs to `piece k`. -/
theorem sum_smul_hClass_pow_mem_piece (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (a : NonemptyColored π → ℝ) (k : ℕ) :
    (∑ U : NonemptyColored π, a U • hClass π hfib U.1) ^ k ∈ (coloredFan π hfib).piece k := by
  rw [← divisorClass_hCoordEquiv_symm π hfib a]
  exact (coloredRealizedFan π hfib).divisorClass_pow_mem_piece _ k

private lemma pow_sum_smul_eq_sum_prod {α A : Type*} [Fintype α] [CommRing A] [Algebra ℝ A]
    (a : α → ℝ) (v : α → A) (n : ℕ) :
    (∑ u : α, a u • v u) ^ n =
      ∑ f : Fin n → α, (∏ i : Fin n, a (f i)) • ∏ i : Fin n, v (f i) := by
  have hprod_smul : ∀ (f : Fin n → α) (s : Finset (Fin n)),
      ∏ i ∈ s, (a (f i) • v (f i)) = (∏ i ∈ s, a (f i)) • ∏ i ∈ s, v (f i) := by
    intro f s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj, ih,
        smul_mul_smul_comm]
  calc
    (∑ u : α, a u • v u) ^ n
      = ∏ _i : Fin n, ∑ u : α, a u • v u := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ∑ f : Fin n → α, ∏ i : Fin n, (a (f i) • v (f i)) :=
        Fintype.prod_sum (fun _ u ↦ a u • v u)
    _ = ∑ f : Fin n → α, (∏ i : Fin n, a (f i)) • ∏ i : Fin n, v (f i) :=
        Finset.sum_congr rfl fun f _ ↦ hprod_smul f Finset.univ

/-- The Chow intersection polynomial `I(a) = ∫_{Σ^π} (∑_{S ∈ R_π^×} a_S h_S)^n` in the
`h_S`-coordinates (`CDEHLV2.tex` L1433). -/
noncomputable def degPolyH (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    MvPolynomial (NonemptyColored π) ℝ :=
  ∑ f : Fin (Fintype.card ι) → NonemptyColored π,
    MvPolynomial.C
      (coloredDeg π hfib
        ⟨∏ i : Fin (Fintype.card ι), hClass π hfib (f i).1,
          prod_hClass_mem_piece π hfib (fun i ↦ (f i).1)⟩) *
      ∏ i : Fin (Fintype.card ι), MvPolynomial.X (f i)

theorem degPolyH_def (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    degPolyH π hfib =
      ∑ f : Fin (Fintype.card ι) → NonemptyColored π,
        MvPolynomial.C
          (coloredDeg π hfib
            ⟨∏ i : Fin (Fintype.card ι), hClass π hfib (f i).1,
              prod_hClass_mem_piece π hfib (fun i ↦ (f i).1)⟩) *
          ∏ i : Fin (Fintype.card ι), MvPolynomial.X (f i) := by rfl

/-- Evaluating `degPolyH π hfib` at `a` computes `∫_{Σ^π} (∑_U a_U h_U)^n`. -/
theorem eval_degPolyH (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (a : NonemptyColored π → ℝ) :
    MvPolynomial.eval a (degPolyH π hfib) =
      coloredDeg π hfib
        ⟨(∑ U : NonemptyColored π, a U • hClass π hfib U.1) ^ Fintype.card ι,
          sum_smul_hClass_pow_mem_piece π hfib a (Fintype.card ι)⟩ := by
  have hpiece :
      (⟨(∑ U : NonemptyColored π, a U • hClass π hfib U.1) ^ Fintype.card ι,
          sum_smul_hClass_pow_mem_piece π hfib a (Fintype.card ι)⟩ :
        (coloredFan π hfib).piece (Fintype.card ι)) =
      ∑ f : Fin (Fintype.card ι) → NonemptyColored π,
        (∏ i : Fin (Fintype.card ι), a (f i)) •
          ⟨∏ i : Fin (Fintype.card ι), hClass π hfib (f i).1,
            prod_hClass_mem_piece π hfib (fun i ↦ (f i).1)⟩ := by
    apply Subtype.ext
    change (∑ U : NonemptyColored π, a U • hClass π hfib U.1) ^ Fintype.card ι = _
    rw [pow_sum_smul_eq_sum_prod, ← Submodule.subtype_apply, map_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [map_smul]; rfl
  rw [hpiece, map_sum, degPolyH_def]
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, map_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The Chow intersection polynomial in the rank coordinates `(rk(S))_{S ∈ R_π^×}`, obtained by
substituting the `h_S`-coordinate linear transformation into `degPolyH π hfib`. -/
noncomputable def degPolyRk (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    MvPolynomial (NonemptyColored π) ℝ :=
  MvPolynomial.aeval
    (fun U : NonemptyColored π ↦
      ∑ T : NonemptyColored π with U.1.1 ⊆ T.1.1,
        ∑ S : NonemptyColored π with S.1.1 ⊆ T.1.1,
          MvPolynomial.C ((-1 : ℝ) ^ (T.1.1.card + S.1.1.card + U.1.1.card + 1)) *
            MvPolynomial.X S)
    (degPolyH π hfib)

theorem degPolyRk_def (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    degPolyRk π hfib =
      MvPolynomial.aeval
        (fun U : NonemptyColored π ↦
          ∑ T : NonemptyColored π with U.1.1 ⊆ T.1.1,
            ∑ S : NonemptyColored π with S.1.1 ⊆ T.1.1,
              MvPolynomial.C ((-1 : ℝ) ^ (T.1.1.card + S.1.1.card + U.1.1.card + 1)) *
                MvPolynomial.X S)
        (degPolyH π hfib) := by rfl

/-- Evaluating `degPolyRk π hfib` at `c` agrees with evaluating `degPolyH π hfib` at
`hCoordEquiv π c`. -/
theorem eval_degPolyRk_eq_eval_degPolyH (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (c : NonemptyColored π → ℝ) :
    MvPolynomial.eval c (degPolyRk π hfib) =
      MvPolynomial.eval (hCoordEquiv π c) (degPolyH π hfib) := by
  let g : NonemptyColored π → MvPolynomial (NonemptyColored π) ℝ := fun U ↦
    ∑ T : NonemptyColored π with U.1.1 ⊆ T.1.1,
      ∑ S : NonemptyColored π with S.1.1 ⊆ T.1.1,
        MvPolynomial.C ((-1 : ℝ) ^ (T.1.1.card + S.1.1.card + U.1.1.card + 1)) *
          MvPolynomial.X S
  have hcomp : (MvPolynomial.aeval c).comp (MvPolynomial.aeval g) =
      MvPolynomial.aeval (hCoordEquiv π c) := by
    refine MvPolynomial.algHom_ext fun U ↦ ?_
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, g, map_sum, map_mul,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hCoordEquiv_apply]
  have h := congrArg (fun φ : MvPolynomial (NonemptyColored π) ℝ →ₐ[ℝ] ℝ ↦ φ (degPolyH π hfib))
    hcomp
  rw [degPolyRk_def]
  simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using h

/-- Evaluating `degPolyRk π hfib` at `c` computes `∫_{Σ^π} D(c)^n` for any ray-coefficient vector
`c : NonemptyColored π → ℝ` (in particular for `c = fun S ↦ rk S.1`). -/
theorem eval_degPolyRk_eq_coloredDeg_divisorClass_pow (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (c : NonemptyColored π → ℝ) :
    MvPolynomial.eval c (degPolyRk π hfib) =
      coloredDeg π hfib
        ⟨((coloredRealizedFan π hfib).divisorClass c) ^ Fintype.card ι,
          (coloredRealizedFan π hfib).divisorClass_pow_mem_piece c (Fintype.card ι)⟩ := by
  rw [eval_degPolyRk_eq_eval_degPolyH, eval_degPolyH]
  have hdiv : (coloredRealizedFan π hfib).divisorClass c =
      ∑ U : NonemptyColored π, hCoordEquiv π c U • hClass π hfib U.1 := by
    conv_lhs => rw [← (hCoordEquiv π).symm_apply_apply c]
    exact divisorClass_hCoordEquiv_symm π hfib (hCoordEquiv π c)
  exact congrArg (coloredDeg π hfib) (Subtype.ext (congrArg (· ^ Fintype.card ι) hdiv.symm))

end DegreePolynomials

/-! ### 3. Theorem B (`thm:multimatroid_integral`) & Theorem 5.7 (`thm:h-integrals-v2`) -/

section TheoremB

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- Equality of the Chow degree polynomial `degPolyRk` and the combinatorial volume polynomial
`volPolyRk` in the rank coordinates `(rk(S))_{S ∈ R_π^×}`. -/
theorem degPolyRk_eq_volPolyRk (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    degPolyRk π hfib = volPolyRk π := by
  have hπ : Function.Surjective π := surjective_of_two_le_card_fiber hfib
  refine mvPolynomial_eq_of_eval_eq_on_isOpen (isOpen_cubicalMultimatroidSpace π)
    ⟨_, cubicalCardRank_mem_cubicalMultimatroidSpace π⟩ fun c hc ↦ ?_
  have hc_cm : IsChainConcaveMono π c :=
    (mem_cubicalMultimatroidSpace_iff.mp hc).isChainConcaveMono
  have hc_rm : IsRealMultimatroid π (cExt c) :=
    cubicalMultimatroidSpace_subset_realMultimatroidSpace hπ hc
  have hc_ext : (fun S : NonemptyColored π ↦ cExt c S.1) = c := funext (cExt_of_nonempty c)
  rw [eval_degPolyRk_eq_coloredDeg_divisorClass_pow]
  conv_lhs => rw [← hc_ext]
  rw [coloredDeg_eq_volIPCComb_of_isChainConcaveMono π hfib (cExt c) (cExt_bot c)
      (by rwa [hc_ext]),
    volIPCComb_eq_eval_volPolyRk π hc_rm, hc_ext]

/-- **Theorem B / Theorem 5.1 (`thm:multimatroid_integral`, combinatorial volume form)**: for
every `ℝ`-multimatroid `rk` on `(E, π)`, `∫_{Σ^π} (D_M)^n = volIPCComb π rk`. -/
theorem coloredDeg_realMultimatroid_eq_volIPCComb (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) {rk : ColoredFinset π → ℝ}
    (hrk : IsRealMultimatroid π rk) :
    coloredDeg π hfib
        ⟨((coloredRealizedFan π hfib).divisorClass (fun S ↦ rk S.1)) ^ Fintype.card ι,
          (coloredRealizedFan π hfib).divisorClass_pow_mem_piece (fun S ↦ rk S.1)
            (Fintype.card ι)⟩ =
      volIPCComb π rk := by
  rw [← eval_degPolyRk_eq_coloredDeg_divisorClass_pow π hfib (fun S ↦ rk S.1),
    degPolyRk_eq_volPolyRk π hfib, volIPCComb_eq_eval_volPolyRk π hrk]

/-- **Theorem B / Theorem 5.1 (`thm:multimatroid_integral`, `N^π_ℝ` volume form)**: for every
`ℝ`-multimatroid `rk` on `(E, π)`, `∫_{Σ^π} (D_M)^n = volIPCNpi π hfib rk`. -/
theorem coloredDeg_realMultimatroid_eq_volIPCNpi (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) {rk : ColoredFinset π → ℝ}
    (hrk : IsRealMultimatroid π rk) :
    coloredDeg π hfib
        ⟨((coloredRealizedFan π hfib).divisorClass (fun S ↦ rk S.1)) ^ Fintype.card ι,
          (coloredRealizedFan π hfib).divisorClass_pow_mem_piece (fun S ↦ rk S.1)
            (Fintype.card ι)⟩ =
      volIPCNpi π hfib rk := by
  rw [coloredDeg_realMultimatroid_eq_volIPCComb π hfib hrk, volIPCNpi_eq_volIPCComb]

/-- **Theorem B (`thm:B`, Bouchet multimatroid form)**: for every multimatroid `rk` on `(E, π)`,
`∫_{Σ^π} (D_M)^n = volIPCNpi π hfib (fun S ↦ (rk S : ℝ))`. -/
theorem coloredDeg_multimatroid_eq_volIPCNpi (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {rk : ColoredFinset π → ℕ} (hM : IsMultimatroid π rk) :
    coloredDeg π hfib
        ⟨((coloredRealizedFan π hfib).divisorClass (fun S ↦ (rk S.1 : ℝ))) ^ Fintype.card ι,
          (coloredRealizedFan π hfib).divisorClass_pow_mem_piece (fun S ↦ (rk S.1 : ℝ))
            (Fintype.card ι)⟩ =
      volIPCNpi π hfib (fun S ↦ (rk S : ℝ)) :=
  coloredDeg_realMultimatroid_eq_volIPCNpi π hfib (rk := fun S ↦ (rk S : ℝ))
    hM.isRealMultimatroid

/-- **Theorem 5.7 (`thm:h-integrals-v2`, equivalence statement)**: the equality
`∫_{Σ^π} (D_M)^n = vol(IPC(M))` for all `ℝ`-multimatroids is equivalent to the polynomial
identity `I(a) = V(a)` (`degPolyH π hfib = volPoly π`). -/
theorem thm_multimatroid_integral_iff_degPolyH_eq_volPoly (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    (∀ rk : ColoredFinset π → ℝ, IsRealMultimatroid π rk →
      coloredDeg π hfib
          ⟨((coloredRealizedFan π hfib).divisorClass (fun S ↦ rk S.1)) ^ Fintype.card ι,
            (coloredRealizedFan π hfib).divisorClass_pow_mem_piece _ (Fintype.card ι)⟩ =
        volIPCNpi π hfib rk) ↔
      degPolyH π hfib = volPoly π := by
  constructor
  · intro hThm
    have hπ : Function.Surjective π := surjective_of_two_le_card_fiber hfib
    have hRk : degPolyRk π hfib = volPolyRk π := by
      refine mvPolynomial_eq_of_eval_eq_on_isOpen (isOpen_cubicalMultimatroidSpace π)
        ⟨_, cubicalCardRank_mem_cubicalMultimatroidSpace π⟩ fun c hc ↦ ?_
      have hc_rm : IsRealMultimatroid π (cExt c) :=
        cubicalMultimatroidSpace_subset_realMultimatroidSpace hπ hc
      have hc_ext : (fun S : NonemptyColored π ↦ cExt c S.1) = c := funext (cExt_of_nonempty c)
      rw [eval_degPolyRk_eq_coloredDeg_divisorClass_pow]
      conv_lhs => rw [← hc_ext]
      rw [hThm (cExt c) hc_rm, volIPCNpi_eq_volIPCComb, volIPCComb_eq_eval_volPolyRk π hc_rm,
        hc_ext]
    refine MvPolynomial.funext fun a ↦ ?_
    have heval := congrArg (MvPolynomial.eval ((hCoordEquiv π).symm a)) hRk
    rwa [eval_degPolyRk_eq_eval_degPolyH, eval_volPolyRk_eq_eval_volPoly,
      (hCoordEquiv π).apply_symm_apply] at heval
  · intro hPoly rk hrk
    refine (eval_degPolyRk_eq_coloredDeg_divisorClass_pow π hfib (fun S ↦ rk S.1)).symm.trans ?_
    rw [eval_degPolyRk_eq_eval_degPolyH, hPoly, ← volIPCComb_eq_eval_volPoly π hrk,
      volIPCNpi_eq_volIPCComb]

/-- **Theorem 5.7 (`thm:h-integrals-v2`, polynomial identity)**: `I(a) = V(a)`, i.e.,
`degPolyH π hfib = volPoly π` in `MvPolynomial (NonemptyColored π) ℝ`. -/
theorem degPolyH_eq_volPoly (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    degPolyH π hfib = volPoly π :=
  (thm_multimatroid_integral_iff_degPolyH_eq_volPoly π hfib).mp fun _ hrk ↦
    coloredDeg_realMultimatroid_eq_volIPCNpi π hfib hrk

end TheoremB

/-! ### 4. Theorem A (`thm:h-integrals`) and Concrete Intended-Domain Witnesses -/

section TheoremA

private lemma prod_X_eq_monomial {α : Type*} {n : ℕ} (g : Fin n → α) (s : Finset (Fin n)) :
    (∏ i ∈ s, MvPolynomial.X (g i) : MvPolynomial α ℝ) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (g i) 1) (1 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← MvPolynomial.C_apply, MvPolynomial.C_1]
  | insert j s hj ih =>
    have hX : (MvPolynomial.X (g j) : MvPolynomial α ℝ) =
        MvPolynomial.monomial (Finsupp.single (g j) 1) (1 : ℝ) := by
      simpa using MvPolynomial.X_pow_eq_monomial (R := ℝ) (n := g j) (e := 1)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, hX, MvPolynomial.monomial_mul_monomial,
      mul_one]

private lemma finsupp_sum_apply {ι α : Type*} (s : Finset ι) (φ : ι → (α →₀ ℕ)) (a : α) :
    (∑ i ∈ s, φ i) a = ∑ i ∈ s, φ i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finsupp.add_apply, Finset.sum_insert hj, ih]

private lemma exists_perm_of_sum_single_eq {α : Type*} {n : ℕ} {f g : Fin n → α}
    (hsum : (∑ i : Fin n, Finsupp.single (g i) (1 : ℕ)) =
      ∑ i : Fin n, Finsupp.single (f i) 1) :
    ∃ σ : Equiv.Perm (Fin n), g = f ∘ σ := by
  classical
  have hcount : ∀ (h : Fin n → α) (a : α),
      (∑ i : Fin n, Finsupp.single (h i) (1 : ℕ)) a = Fintype.card {i : Fin n // h i = a} := by
    intro h a
    rw [finsupp_sum_apply, Fintype.card_subtype]
    simp [Finsupp.single_apply, eq_comm]
  have hcard : ∀ a : α, Fintype.card {i : Fin n // g i = a} =
      Fintype.card {i : Fin n // f i = a} := fun a ↦ by
    rw [← hcount g a, ← hcount f a, hsum]
  let e : ∀ a : α, {i : Fin n // g i = a} ≃ {i : Fin n // f i = a} :=
    fun a ↦ Fintype.equivOfCardEq (hcard a)
  let fibEquiv (h : Fin n → α) : (Σ a : α, {i : Fin n // h i = a}) ≃ Fin n :=
    ⟨fun p ↦ p.2.1, fun i ↦ ⟨h i, i, rfl⟩, fun ⟨_, _, rfl⟩ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨(fibEquiv g).symm.trans ((Equiv.sigmaCongrRight e).trans (fibEquiv f)), ?_⟩
  funext i
  exact ((e (g i) ⟨i, rfl⟩).2).symm

private lemma eq_of_sum_C_mul_prod_X_eq {α : Type*} [Fintype α] {n : ℕ}
    {c₁ c₂ : (Fin n → α) → ℝ}
    (hc₁ : ∀ (f : Fin n → α) (σ : Equiv.Perm (Fin n)), c₁ (f ∘ σ) = c₁ f)
    (hc₂ : ∀ (f : Fin n → α) (σ : Equiv.Perm (Fin n)), c₂ (f ∘ σ) = c₂ f)
    (hEq : (∑ g : Fin n → α, MvPolynomial.C (c₁ g) * ∏ i : Fin n, MvPolynomial.X (g i)) =
      ∑ g : Fin n → α, MvPolynomial.C (c₂ g) * ∏ i : Fin n, MvPolynomial.X (g i))
    (f : Fin n → α) :
    c₁ f = c₂ f := by
  classical
  let d : α →₀ ℕ := ∑ i : Fin n, Finsupp.single (f i) 1
  let F : Finset (Fin n → α) :=
    Finset.univ.filter fun g : Fin n → α ↦ (∑ i : Fin n, Finsupp.single (g i) 1) = d
  have hcoeff : ∀ (c : (Fin n → α) → ℝ),
      (∀ (h : Fin n → α) (σ : Equiv.Perm (Fin n)), c (h ∘ σ) = c h) →
      (∑ g : Fin n → α, MvPolynomial.C (c g) * ∏ i : Fin n, MvPolynomial.X (g i)).coeff d =
        (F.card : ℝ) * c f := by
    intro c hc
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ g : Fin n → α,
        (MvPolynomial.C (c g) * ∏ i : Fin n, MvPolynomial.X (g i)).coeff d =
          if (∑ i : Fin n, Finsupp.single (g i) 1) = d then c g else 0 := fun g ↦ by
      rw [MvPolynomial.coeff_C_mul, prod_X_eq_monomial, MvPolynomial.coeff_monomial]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    have hconst : ∀ g ∈ F, c g = c f := fun g hg ↦ by
      obtain ⟨σ, rfl⟩ := exists_perm_of_sum_single_eq (Finset.mem_filter.mp hg).2
      exact hc f σ
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hfF : f ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ f, rfl⟩
  have hF_pos : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨f, hfF⟩).ne'
  have hd := congrArg (fun p : MvPolynomial α ℝ ↦ p.coeff d) hEq
  rw [hcoeff c₁ hc₁, hcoeff c₂ hc₂] at hd
  exact mul_left_cancel₀ hF_pos hd

section GeneralTransversals

variable {E ι : Type*} [Fintype E] [Fintype ι]

/-- Permuting a tuple `S : Fin (Fintype.card ι) → ColoredFinset π` preserves `transversals π S`. -/
theorem transversals_comp_perm (π : E → ι) (S : Fin (Fintype.card ι) → ColoredFinset π)
    (σ : Equiv.Perm (Fin (Fintype.card ι))) :
    transversals π (S ∘ σ) = transversals π S := by
  ext T
  simp only [mem_transversals_iff, Function.comp_apply]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨φ, hφ⟩ ↦ ⟨σ.symm.trans φ, fun j ↦ ?_⟩,
     fun ⟨ψ, hψ⟩ ↦ ⟨σ.trans ψ, fun i ↦ hψ (σ i)⟩⟩
  simpa using hφ (σ.symm j)

end GeneralTransversals

section MainTheoremA

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- **Theorem A (`thm:h-integrals`, `eq:TheoremAgoal`)**: for any collection
`S_1, …, S_n ∈ R_π` of `π`-colored subsets (with repetitions and `⊥` allowed),
`∫_{Σ^π} h_{S_1} ⋯ h_{S_n} = |T_π(S_1, …, S_n)|`. -/
theorem coloredDeg_prod_hClass_eq_card_transversals (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (S : Fin (Fintype.card ι) → ColoredFinset π) :
    coloredDeg π hfib
        ⟨∏ i : Fin (Fintype.card ι), hClass π hfib (S i),
          prod_hClass_mem_piece π hfib S⟩ =
      ((transversals π S).card : ℝ) := by
  by_cases hne : ∀ i : Fin (Fintype.card ι), (S i).1.Nonempty
  · let f : Fin (Fintype.card ι) → NonemptyColored π := fun i ↦ ⟨S i, hne i⟩
    have hpoly :
        (∑ g : Fin (Fintype.card ι) → NonemptyColored π,
            MvPolynomial.C
              (coloredDeg π hfib
                ⟨∏ i : Fin (Fintype.card ι), hClass π hfib (g i).1,
                  prod_hClass_mem_piece π hfib (fun i ↦ (g i).1)⟩) *
              ∏ i : Fin (Fintype.card ι), MvPolynomial.X (g i)) =
          ∑ g : Fin (Fintype.card ι) → NonemptyColored π,
            MvPolynomial.C (((transversals π (fun i ↦ (g i).1)).card : ℝ)) *
              ∏ i : Fin (Fintype.card ι), MvPolynomial.X (g i) := by
      rw [← degPolyH_def]
      exact degPolyH_eq_volPoly π hfib
    exact eq_of_sum_C_mul_prod_X_eq
      (fun g σ ↦ congrArg (coloredDeg π hfib)
        (Subtype.ext (Equiv.prod_comp σ (fun i ↦ hClass π hfib (g i).1))))
      (fun g σ ↦ by
        change ((transversals π ((fun i ↦ (g i).1) ∘ σ)).card : ℝ) = _
        rw [transversals_comp_perm])
      hpoly f
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have hbot : S i₀ = ⊥ := ColoredFinset.ext hi₀
    have hprod0 : (∏ i : Fin (Fintype.card ι), hClass π hfib (S i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hbot, hClass_bot])
    have hdeg0 :
        coloredDeg π hfib
          ⟨∏ i : Fin (Fintype.card ι), hClass π hfib (S i),
            prod_hClass_mem_piece π hfib S⟩ = 0 := by
      rw [show (⟨∏ i, hClass π hfib (S i), prod_hClass_mem_piece π hfib S⟩ :
          (coloredFan π hfib).piece (Fintype.card ι)) = 0 from Subtype.ext hprod0, map_zero]
    have htr0 : transversals π S = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun T hT ↦ ?_
      obtain ⟨_, φ, hφ⟩ := mem_transversals_iff.mp hT
      have hm := hφ i₀
      rw [hbot, ColoredFinset.coe_bot] at hm
      exact Finset.notMem_empty _ hm
    rw [hdeg0, htr0, Finset.card_empty, Nat.cast_zero]

end MainTheoremA

section ConcreteWitnesses

/-- Non-vacuity and concrete evaluation of **Theorem B** on `Bool × Fin 2 → Fin 2` for both the
non-cubical Bouchet multimatroid `crossingRank` (`∫ D_M^2 = 6`) and the cubical `ℝ`-multimatroid
`cubicalFiveFourSix` (`∫ D_M^2 = 124`). -/
theorem thmB_crossingRank_and_cubicalFiveFourSix_witness :
    let π : Bool × Fin 2 → Fin 2 := Prod.snd
    coloredDeg π fin2_hfib
        ⟨((coloredRealizedFan π fin2_hfib).divisorClass (fun S ↦ (crossingRank S.1 : ℝ))) ^
            Fintype.card (Fin 2),
          (coloredRealizedFan π fin2_hfib).divisorClass_pow_mem_piece _ _⟩ = 6 ∧
      coloredDeg π fin2_hfib
        ⟨((coloredRealizedFan π fin2_hfib).divisorClass (fun S ↦ cubicalFiveFourSix S.1)) ^
            Fintype.card (Fin 2),
          (coloredRealizedFan π fin2_hfib).divisorClass_pow_mem_piece _ _⟩ = 124 := by
  intro π
  exact ⟨(coloredDeg_multimatroid_eq_volIPCNpi π fin2_hfib isMultimatroid_crossingRank).trans
      exIPC1_crossingRank_witness.1,
    (coloredDeg_realMultimatroid_eq_volIPCNpi π fin2_hfib
      isRealMultimatroid_cubicalFiveFourSix).trans exIPC2_cubicalFiveFourSix_witness.1⟩

/-- Non-vacuity witness for **Theorem B** beyond the pseudo-cubical locus: the non-pseudo-cubical
`ℝ`-multimatroid of Remark 5.4 satisfies `¬ IsChainConcaveMono` yet obeys
`∫_{Σ^π} D_M^2 = volIPCNpi`. -/
theorem thmB_nonPseudoCubical_witness :
    let π : Bool × Fin 2 → Fin 2 := Prod.snd
    let rk : ColoredFinset π → ℝ := fun S ↦ ∑ e ∈ S.1, if e.2 = 0 then (2 : ℝ) else 1
    IsRealMultimatroid π rk ∧ ¬ IsChainConcaveMono π (fun S ↦ rk S.1) ∧
      coloredDeg π fin2_hfib
        ⟨((coloredRealizedFan π fin2_hfib).divisorClass (fun S ↦ rk S.1)) ^ Fintype.card (Fin 2),
          (coloredRealizedFan π fin2_hfib).divisorClass_pow_mem_piece _ _⟩ =
        volIPCNpi π fin2_hfib rk := by
  intro π rk
  obtain ⟨hrm, hnconc, _, _⟩ := remark54_nonPseudoCubical_separation
  exact ⟨hrm, hnconc, coloredDeg_realMultimatroid_eq_volIPCNpi π fin2_hfib hrm⟩

/-- The colored pair `{(b₀, 0), (b₁, 1)}` on `Bool × Fin 2 → Fin 2`. -/
def fin2ColoredPair (b₀ b₁ : Bool) : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2) :=
  ⟨{(b₀, 0), (b₁, 1)}, by
    simp only [isColored_iff_forall, Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl) b (rfl | rfl) h <;> simp_all⟩

private def fin2PairEquiv (b₀ b₁ : Bool) (swap : Bool) :
    Fin (Fintype.card (Fin 2)) ≃ ↥(fin2ColoredPair b₀ b₁).1 where
  toFun i :=
    if (i.1 = 0) != swap then
      ⟨(b₀, 0), Finset.mem_insert_self _ _⟩
    else
      ⟨(b₁, 1), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  invFun t :=
    if (t.1.2 = 0) != swap then ⟨0, by decide⟩ else ⟨1, by decide⟩
  left_inv i := by
    have hi : i.1 < 2 := by simpa using i.2
    rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h | h <;>
      cases swap <;> ext <;> simp [h]
  right_inv := by
    rintro ⟨t, ht⟩
    rcases Finset.mem_insert.mp ht with rfl | ht
    · cases swap <;> rfl
    · rw [Finset.mem_singleton] at ht; subst ht; cases swap <;> rfl

/-- Concrete evaluation of **Theorem A** on `Bool × Fin 2 → Fin 2`: for the two anti-diagonal
colored pairs `S₀ = {(true, 0), (false, 1)}` and `S₁ = {(false, 0), (true, 1)}`,
`∫_{Σ^π} h_{S_0} h_{S_1} = |T_π(S_0, S_1)| = 2`. -/
theorem thmA_antidiagonal_witness :
    let π : Bool × Fin 2 → Fin 2 := Prod.snd
    let S : Fin (Fintype.card (Fin 2)) → ColoredFinset π :=
      fun i ↦ if i.1 = 0 then fin2ColoredPair true false else fin2ColoredPair false true
    coloredDeg π fin2_hfib ⟨∏ i, hClass π fin2_hfib (S i), prod_hClass_mem_piece π fin2_hfib S⟩ =
      2 := by
  intro π S
  rw [coloredDeg_prod_hClass_eq_card_transversals π fin2_hfib S]
  have htr : transversals π S = {fin2ColoredPair true true, fin2ColoredPair false false} := by
    ext T
    rw [mem_transversals_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hT, φ, hφ⟩
      let i0 : Fin (Fintype.card (Fin 2)) := ⟨0, by decide⟩
      let i1 : Fin (Fintype.card (Fin 2)) := ⟨1, by decide⟩
      have h0 : (φ i0).1 ∈ (fin2ColoredPair true false).1 := by simpa [S, i0] using hφ i0
      have h1 : (φ i1).1 ∈ (fin2ColoredPair false true).1 := by simpa [S, i1] using hφ i1
      simp only [fin2ColoredPair, Finset.mem_insert, Finset.mem_singleton] at h0 h1
      have hsub : {(φ i0).1, (φ i1).1} ⊆ T.1 :=
        Finset.insert_subset_iff.mpr ⟨(φ i0).2, Finset.singleton_subset_iff.mpr (φ i1).2⟩
      have hne01 : (φ i0).1 ≠ (φ i1).1 := fun h ↦ by
        have := φ.injective (Subtype.ext h); exact absurd (congrArg Fin.val this) (by decide)
      have hTeq : T.1 = {(φ i0).1, (φ i1).1} :=
        (Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair hne01, hT.card_eq]; decide)).symm
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exfalso
        exact hne01 (T.isColored (h0 ▸ (φ i0).2) (h1 ▸ (φ i1).2) (by rw [h0, h1]))
      · left; exact ColoredFinset.ext (by rw [hTeq, h0, h1]; rfl)
      · right; exact ColoredFinset.ext (by rw [hTeq, h0, h1, Finset.pair_comm]; rfl)
      · exfalso
        exact hne01 (T.isColored (h0 ▸ (φ i0).2) (h1 ▸ (φ i1).2) (by rw [h0, h1]))
    · rintro (rfl | rfl)
      · refine ⟨isMaxColored_iff_isColored_and_card_eq.mpr
            ⟨(fin2ColoredPair true true).isColored, by
              change ({(true, (0 : Fin 2)), (true, 1)} : Finset (Bool × Fin 2)).card = _
              rw [Finset.card_pair (by decide)]; decide⟩,
          fin2PairEquiv true true false, fun i ↦ ?_⟩
        have hi : i.1 < 2 := by simpa using i.2
        rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h | h
        · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h
          subst hi0; decide
        · have hi1 : i = ⟨1, by decide⟩ := Fin.ext h
          subst hi1; decide
      · refine ⟨isMaxColored_iff_isColored_and_card_eq.mpr
            ⟨(fin2ColoredPair false false).isColored, by
              change ({(false, (0 : Fin 2)), (false, 1)} : Finset (Bool × Fin 2)).card = _
              rw [Finset.card_pair (by decide)]; decide⟩,
          fin2PairEquiv false false true, fun i ↦ ?_⟩
        have hi : i.1 < 2 := by simpa using i.2
        rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h | h
        · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h
          subst hi0; decide
        · have hi1 : i = ⟨1, by decide⟩ := Fin.ext h
          subst hi1; decide
  have hne : fin2ColoredPair true true ≠ fin2ColoredPair false false := fun h ↦ by
    have hm : (true, (0 : Fin 2)) ∈ (fin2ColoredPair false false).1 :=
      (congrArg ColoredFinset.val h) ▸ Finset.mem_insert_self _ _
    simp [fin2ColoredPair] at hm
  rw [htr, Finset.card_pair hne]
  norm_num

end ConcreteWitnesses

end TheoremA

end Papers.arxiv_2311_09314
