module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Akshar S. Nair, Gregory
   K. Sankaran, Ali K. Uncu, "Lazard-style CAD and Equational Constraints", arXiv:2302.05813,
   https://arxiv.org/abs/2302.05813, DOI: https://doi.org/10.1145/3597066.3597090. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05813.Defs
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Analytic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Analysis.MvPolynomial.Lazard.RealRoots
import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.Local
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Brown–McCallum Analytic Lifting (Theorem 1)

This module proves **Theorem 1** (`thm:projectiondelineable`, `main.tex:502-506`, Brown–McCallum
2020 Theorem 3) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
over a connected analytic submanifold `S ⊆ ℝⁿ` on which `disc(f)` and `lc(f)` are lex-least
invariant and `f` never vanishes identically at any point of `S`, the polynomial `f` is
analytically Lazard delineable on `S` and lex-least invariant on every Lazard section and sector
over `S`.

The proof translates `xₙ₊₁ ↦ xₙ₊₁ + t₀` locally around each `a ∈ S` with `f(a, t₀) ≠ 0`, making
the shifted trailing/constant coefficient nonvanishing (hence lex-least valuation `0`) on a
neighborhood while preserving `lc(f)` and `disc(f)`, invokes `TauCeti`'s chart-local analytic
Lazard root theorem, shifts back, and glues locally-to-globally via
`TauCeti.nonempty_lazardDelineation_of_locally`.

## Main results

* `discr_comp_X_add_C`: translation invariance `(p.comp (X + C t)).discr = p.discr` over any
  integral domain.
* `nonempty_lazardDelineation_of_no_curtain`: Lazard delineability of `f` on `S` when `disc(f)`
  and `lc(f)` are lex-least invariant and `f` has no curtain at any point of `S`.
* `brownMcCallum_analytic_delineable`: Theorem 1 (`thm:projectiondelineable`), yielding analytic
  section functions and lex-least invariance on all Lazard sections and sectors.
-/

public section

open Filter Polynomial Real Set TauCeti Topology

namespace Papers.arxiv_2302_05813

/-- Over any integral domain, translating a polynomial by `X ↦ X + C t` preserves its
discriminant. -/
theorem discr_comp_X_add_C {R : Type*} [CommRing R] [IsDomain R] (p : R[X]) (t : R) :
    (p.comp (X + C t)).discr = p.discr := by
  classical
  by_cases hdeg : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdeg, C_comp, discr_C]
  have hp0 : p ≠ 0 := fun h ↦ hdeg (by simp [h])
  let K := AlgebraicClosure (FractionRing R)
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ :=
    (algebraMap (FractionRing R) K).injective.comp
      (IsFractionRing.injective R (FractionRing R))
  apply hφ
  have hqdeg : (p.map φ).natDegree = p.natDegree := natDegree_map_eq_of_injective hφ p
  have hqcomp_deg : ((p.comp (X + C t)).map φ).natDegree = (p.comp (X + C t)).natDegree :=
    natDegree_map_eq_of_injective hφ _
  rw [← discr_map_of_natDegree_eq φ hqcomp_deg, ← discr_map_of_natDegree_eq φ hqdeg]
  have hq0 : p.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hp0
  have hlc : (p.map φ).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hsplits : (p.map φ).Splits := IsAlgClosed.splits (p.map φ)
  have hcard : (p.map φ).roots.card = p.natDegree := by
    rw [← hqdeg]
    exact hsplits.natDegree_eq_card_roots.symm
  obtain ⟨r, hr⟩ : ∃ r : Fin p.natDegree → K, (p.map φ).roots = Finset.univ.val.map r := by
    let l := (p.map φ).roots.toList
    have hl : l.length = p.natDegree := by rw [Multiset.length_toList, hcard]
    refine ⟨fun i ↦ l[i.1]'(by omega), ?_⟩
    have hl_eq : List.ofFn (fun i : Fin p.natDegree ↦ l[i.1]'(by omega)) = l := by
      refine List.ext_getElem (by simp [hl]) fun i hi _ ↦ by simp
    calc (p.map φ).roots = (l : Multiset K) := (Multiset.coe_toList _).symm
      _ = (List.ofFn (fun i : Fin p.natDegree ↦ l[i.1]'(by omega)) : Multiset K) := by
            rw [hl_eq]
      _ = ((List.finRange p.natDegree).map (fun i : Fin p.natDegree ↦ l[i.1]'(by omega)) :
            Multiset K) := by rw [List.ofFn_eq_map]
      _ = Finset.univ.val.map (fun i : Fin p.natDegree ↦ l[i.1]'(by omega)) := rfl
  set c : K := (p.map φ).leadingCoeff
  have hfac : p.map φ = C c * ∏ i : Fin p.natDegree, (X - C (r i)) := by
    conv_lhs => rw [hsplits.eq_prod_roots]
    rw [hr, Multiset.map_map, ← Finset.prod_eq_multiset_prod]
    rfl
  have hmap_comp : (p.comp (X + C t)).map φ =
      C c * ∏ i : Fin p.natDegree, (X - C (r i - φ t)) := by
    rw [map_comp, Polynomial.map_add, map_X, map_C, hfac, mul_comp, C_comp, prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [sub_comp, X_comp, C_comp, map_sub]
    ring
  rw [hmap_comp, hfac, TauCeti.discr_C_mul _ hlc, TauCeti.discr_C_mul _ hlc]
  have hdeg1 : (∏ i : Fin p.natDegree, (X - C (r i - φ t))).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hdeg2 : (∏ i : Fin p.natDegree, (X - C (r i))).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  rw [hdeg1, hdeg2, discr_prod_X_sub_C, discr_prod_X_sub_C]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  ring

/-- Local shift of a Lazard delineation along `Xₙ ↦ Xₙ + t₀` when `f` has no curtain on `T`. -/
private def shiftLazardDelineation {n : ℕ} {p : Polynomial (MvPolynomial (Fin n) ℝ)}
    {T : Set (Fin n → ℝ)} {t₀ : ℝ}
    (hno : ∀ y ∈ T, p.map (MvPolynomial.eval y) ≠ 0)
    (D' : LazardDelineation (fun _ : Unit ↦ ofPolyLast (p.comp (X + C (MvPolynomial.C t₀)))) T) :
    LazardDelineation (fun _ : Unit ↦ ofPolyLast p) T := by
  have hp_map (y : T) : p.map (MvPolynomial.eval y.1) ≠ 0 := hno y.1 y.2
  have hp'_map (y : T) :
      (p.comp (X + C (MvPolynomial.C t₀))).map (MvPolynomial.eval y.1) =
        (p.map (MvPolynomial.eval y.1)).comp (X + C t₀) := by
    rw [map_comp, Polynomial.map_add, map_X, map_C, MvPolynomial.eval_C]
  have hp'_ne (y : T) : (p.comp (X + C (MvPolynomial.C t₀))).map (MvPolynomial.eval y.1) ≠ 0 := by
    rw [hp'_map]
    intro hz
    have h0 := congrArg (fun q : ℝ[X] ↦ q.comp (X - C t₀)) hz
    rw [zero_comp, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X] at h0
    exact hp_map y h0
  have hres (y : T) :
      (MvPolynomial.optionEquivRight ℝ (Fin n) (MvPolynomial.rename finSuccEquivLast
        (ofPolyLast p))).lazardEval (Polynomial.C ∘ y.1) = p.map (MvPolynomial.eval y.1) := by
    have h1 := MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map
      (f := ofPolyLast p) (α := y.1)
    rw [← toPolyLast_eq, toPolyLast_ofPolyLast] at h1
    exact h1 (hp_map y)
  have hres' (y : T) :
      (MvPolynomial.optionEquivRight ℝ (Fin n) (MvPolynomial.rename finSuccEquivLast
          (ofPolyLast (p.comp (X + C (MvPolynomial.C t₀)))))).lazardEval
          (Polynomial.C ∘ y.1) = (p.map (MvPolynomial.eval y.1)).comp (X + C t₀) := by
    have h1 := MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map
      (f := ofPolyLast (p.comp (X + C (MvPolynomial.C t₀)))) (α := y.1)
    rw [← toPolyLast_eq, toPolyLast_ofPolyLast] at h1
    exact (h1 (hp'_ne y)).trans (hp'_map y)
  have hmult_shift (y : T) (z : ℝ) :
      (p.map (MvPolynomial.eval y.1)).rootMultiplicity (z + t₀) =
        ((p.map (MvPolynomial.eval y.1)).comp (X + C t₀)).rootMultiplicity z := by
    have h1 : Polynomial.taylor t₀ (p.map (MvPolynomial.eval y.1)) =
        (p.map (MvPolynomial.eval y.1)).comp (X + C t₀) := by
      rw [Polynomial.taylor_apply]
    have h2 : Polynomial.taylor z ((p.map (MvPolynomial.eval y.1)).comp (X + C t₀)) =
        Polynomial.taylor (z + t₀) (p.map (MvPolynomial.eval y.1)) := by
      rw [← h1, Polynomial.taylor_taylor]
    rw [← Polynomial.natTrailingDegree_taylor, ← Polynomial.natTrailingDegree_taylor, h2]
  exact
    { nonempty := D'.nonempty
      count := D'.count
      root := fun i y ↦ D'.root i y + t₀
      continuous_root := fun i ↦ (D'.continuous_root i).add continuous_const
      strictMono_root := fun y i j hij ↦ add_lt_add_left (D'.strictMono_root y hij) t₀
      exponent := fun _ ↦ 0
      lazardExponent_eq := fun _ y ↦ by
        refine MvPolynomial.lazardExponent_eq_zero_of_eval_ne_zero ?_
        rw [MvPolynomial.eval_optionEquivRight, ← toPolyLast_eq, toPolyLast_ofPolyLast]
        exact hp_map y
      multiplicity := D'.multiplicity
      rootMultiplicity_root := fun _ i y ↦ by
        rw [hres y, hmult_shift y (D'.root i y), ← hres' y]
        exact D'.rootMultiplicity_root () i y
      exists_root_eq := fun _ y _ z hz ↦ by
        rw [hres y] at hz
        have hz' : ((MvPolynomial.optionEquivRight ℝ (Fin n) (MvPolynomial.rename finSuccEquivLast
            (ofPolyLast (p.comp (X + C (MvPolynomial.C t₀)))))).lazardEval
              (Polynomial.C ∘ y.1)).IsRoot (z - t₀) := by
          rw [hres' y, Polynomial.IsRoot.def, eval_comp, eval_add, eval_X, eval_C,
            sub_add_cancel]
          exact hz
        have hne' : ofPolyLast (p.comp (X + C (MvPolynomial.C t₀))) ≠ 0 := by
          intro h0
          apply hp'_ne y
          have := congrArg toPolyLast h0
          rw [toPolyLast_ofPolyLast, map_zero] at this
          rw [this, Polynomial.map_zero]
        obtain ⟨i, hi⟩ := D'.exists_root_eq () y hne' (z - t₀) hz'
        exact ⟨i, by linarith⟩
      exists_multiplicity_pos := D'.exists_multiplicity_pos }

/-- **Theorem 1, Delineation Construction** (`thm:projectiondelineable`, `main.tex:502-506`,
Brown–McCallum 2020 Theorem 3): if `p ∈ ℝ[x₁, ..., xₙ][xₙ₊₁]` has nonzero formal discriminant and
leading coefficient that are both lex-least invariant on a connected analytic submanifold
`S ⊆ ℝⁿ`, and `f = ofPolyLast p` has no curtain at any point of `S`, then `f` is Lazard
delineable on `S`. -/
theorem nonempty_lazardDelineation_of_no_curtain {n d : ℕ}
    {p : Polynomial (MvPolynomial (Fin n) ℝ)} {S : Set (Fin n → ℝ)}
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hdiscr : p.discr ≠ 0) (hlead : p.leadingCoeff ≠ 0)
    (hdiscr_eq : IsLexLeastInvariant p.discr S)
    (hlead_eq : IsLexLeastInvariant p.leadingCoeff S)
    (hno : ∀ α ∈ S, ¬ HasCurtainAt (ofPolyLast p) {α}) :
    IsLazardDelineable (ofPolyLast p) S := by
  classical
  rw [isLazardDelineable_iff]
  have hmap_ne (α : Fin n → ℝ) (hα : α ∈ S) : p.map (MvPolynomial.eval α) ≠ 0 := by
    intro h0
    apply hno α hα
    rw [hasCurtainAt_iff_map_eval_eq_zero]
    intro β hβ
    rw [mem_singleton_iff.mp hβ, toPolyLast_ofPolyLast]
    exact h0
  apply TauCeti.nonempty_lazardDelineation_of_locally hconn hS.nonempty
  intro a
  -- Pick `t₀ ∈ ℝ` such that `p(a, t₀) ≠ 0`.
  have hfin : ({t : ℝ | (p.map (MvPolynomial.eval a.1)).eval t = 0}).Finite := by
    refine ((p.map (MvPolynomial.eval a.1)).roots.toFinset.finite_toSet).subset fun t ht ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hmap_ne a.1 a.2)]
    exact ht
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, (p.map (MvPolynomial.eval a.1)).eval t₀ ≠ 0 := by
    by_contra! hall
    have huniv : ({t : ℝ | (p.map (MvPolynomial.eval a.1)).eval t = 0}) = Set.univ := by
      ext t; simp [hall t]
    exact Set.infinite_univ (huniv ▸ hfin)
  let p' : Polynomial (MvPolynomial (Fin n) ℝ) := p.comp (X + C (MvPolynomial.C t₀))
  have hp'_lead : p'.leadingCoeff = p.leadingCoeff := by
    have hmon : (X + C (MvPolynomial.C t₀) : Polynomial (MvPolynomial (Fin n) ℝ)).Monic :=
      monic_X_add_C _
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero), hmon.leadingCoeff,
      one_pow, mul_one]
  have hp'_discr : p'.discr = p.discr := discr_comp_X_add_C p (MvPolynomial.C t₀)
  have hp'_coeff0 (x : Fin n → ℝ) :
      MvPolynomial.eval x (p'.coeff 0) = (p.map (MvPolynomial.eval x)).eval t₀ := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
    change MvPolynomial.eval x (p.eval (MvPolynomial.C t₀)) = _
    rw [← Polynomial.eval_map_apply, MvPolynomial.eval_C]
  have hcont_eval (h : MvPolynomial (Fin n) ℝ) :
      Continuous (fun x : Fin n → ℝ ↦ MvPolynomial.eval x h) := by
    induction h using MvPolynomial.induction_on with
    | C r => simpa only [MvPolynomial.eval_C] using continuous_const
    | add p₁ p₂ ih₁ ih₂ =>
      have : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x (p₁ + p₂)) =
          fun x ↦ MvPolynomial.eval x p₁ + MvPolynomial.eval x p₂ := by
        funext x; exact MvPolynomial.eval_add
      rw [this]
      exact Continuous.add ih₁ ih₂
    | mul_X p₁ j ih =>
      have : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x (p₁ * MvPolynomial.X j)) =
          fun x ↦ MvPolynomial.eval x p₁ * x j := by
        funext x; rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      rw [this]
      exact Continuous.mul ih (continuous_apply j)
  have hW_open : IsOpen {x : Fin n → ℝ | MvPolynomial.eval x (p'.coeff 0) ≠ 0} :=
    isOpen_ne.preimage (hcont_eval (p'.coeff 0))
  have haW : a.1 ∈ {x : Fin n → ℝ | MvPolynomial.eval x (p'.coeff 0) ≠ 0} := by
    rw [mem_ofPred_eq, hp'_coeff0]
    exact ht₀
  -- Apply `TauCeti`'s chart-local Lazard root construction to `p'`.
  obtain ⟨e, hae, he⟩ := hS.exists_isAnalyticChart a.1 a.2
  let aChart := TauCeti.firstCoords ℝ n d (e a.1)
  let φ := fun u ↦ e.symm (TauCeti.firstCoords ℝ d n u)
  have hφ : AnalyticAt ℝ φ aChart := he.analyticAt_symm_firstCoords hae a.2
  have hφS : ∀ᶠ u in 𝓝 aChart, φ u ∈ S :=
    (he.eventually_symm_firstCoords_mem hae a.2).mono fun _ hu ↦ hu.2
  have hφW : ∀ᶠ u in 𝓝 aChart, MvPolynomial.eval (φ u) (p'.coeff 0) ≠ 0 := by
    have hcont : Tendsto φ (𝓝 aChart) (𝓝 a.1) := by
      simpa only [φ, aChart, he.symm_firstCoords_firstCoords_apply hae a.2] using
        hφ.continuousAt.tendsto
    exact hcont.eventually (hW_open.mem_nhds haW)
  have hconst_ev : ∀ᶠ u in 𝓝 aChart, (p'.coeff 0).lazardValuation (φ u) = toLex (0 : Fin n →₀ ℕ) :=
    hφW.mono fun u hu ↦ by
      rw [toLex_zero, WithTop.coe_zero, MvPolynomial.lazardValuation_eq_zero_iff]
      exact hu
  have hlead_ev : ∀ᶠ u in 𝓝 aChart,
      p'.leadingCoeff.lazardValuation (φ u) = toLex (p.leadingCoeff.lazardExponent a.1) := by
    rw [hp'_lead]
    exact MvPolynomial.eventually_lazardValuation_eq hlead hφS
      (isLexLeastInvariant_iff.mp hlead_eq) a
  have hdiscr_ev : ∀ᶠ u in 𝓝 aChart,
      p'.discr.lazardValuation (φ u) = toLex (p.discr.lazardExponent a.1) := by
    rw [hp'_discr]
    exact MvPolynomial.eventually_lazardValuation_eq hdiscr hφS
      (isLexLeastInvariant_iff.mp hdiscr_eq) a
  obtain ⟨k, t, V, hV, haV, _, hexponent, ht, hmono, hroots, hpos, hmult⟩ :=
    p'.exists_analyticOnNhd_ordered_lazardEval_roots hφ _ _ _ hlead_ev hconst_ev hdiscr_ev
  let cMap := TauCeti.firstCoords ℝ n d
  let U : Set (Fin n → ℝ) := e.source ∩ (fun y ↦ cMap (e y)) ⁻¹' V
  have hU : IsOpen U := e.isOpen_inter_preimage (hV.preimage cMap.continuous)
  have haU : a.1 ∈ U := ⟨hae, haV⟩
  let T : Set (Fin n → ℝ) := S ∩ U
  let ψ : T → V := fun y ↦ ⟨cMap (e y.1), y.2.2.2⟩
  have hψ : Continuous ψ := Continuous.subtype_mk (cMap.continuous.comp
    (e.continuousOn.comp_continuous continuous_subtype_val fun y ↦ y.2.2.1)) _
  have hφψ (y : T) : φ (ψ y) = y.1 := he.symm_firstCoords_firstCoords_apply y.2.2.1 y.2.1
  let q' := MvPolynomial.optionEquivRight ℝ (Fin n)
    ((MvPolynomial.optionEquivLeft ℝ (Fin n)).symm p')
  have hswap : MvPolynomial.optionEquivRight ℝ (Fin n)
      (MvPolynomial.rename finSuccEquivLast (ofPolyLast p')) = q' := by
    simp only [ofPolyLast_eq, q', MvPolynomial.rename_rename, Equiv.self_comp_symm,
      MvPolynomial.rename_id_apply]
  let D' : LazardDelineation (fun _ : Unit ↦ ofPolyLast p') T :=
    { nonempty := ⟨a.1, a.2, haU⟩
      count := k
      root := fun i y ↦ t i (ψ y)
      continuous_root := fun i ↦
        (ht i).continuousOn.comp_continuous (continuous_subtype_val.comp hψ) fun y ↦ (ψ y).2
      strictMono_root := fun y ↦ hmono (ψ y) (ψ y).2
      exponent := fun _ ↦ q'.lazardExponent (Polynomial.C ∘ φ aChart)
      lazardExponent_eq := fun _ y ↦ by
        rw [hswap, ← hφψ y]
        exact hexponent (ψ y) (ψ y).2
      multiplicity := fun _ i ↦
        (q'.lazardEval (Polynomial.C ∘ φ aChart)).rootMultiplicity (t i aChart)
      rootMultiplicity_root := fun _ i y ↦ by
        rw [hswap, ← hφψ y]
        exact hmult (ψ y) (ψ y).2 i
      exists_root_eq := fun _ y _ z hz ↦ by
        rw [hswap, ← hφψ y] at hz
        exact (hroots (ψ y) (ψ y).2 z).1 hz
      exists_multiplicity_pos := fun i ↦ ⟨(), hpos i⟩ }
  exact ⟨U, hU, haU, ⟨shiftLazardDelineation (fun y hy ↦ hmap_ne y hy.1) D'⟩⟩

/-- **Theorem 1** (`thm:projectiondelineable`, `main.tex:502-506`, Brown–McCallum 2020 Theorem 3):
suppose `f ∈ ℝ[x₁, ..., xₙ₊₁]` has positive degree in `xₙ₊₁` with nonzero formal discriminant, and
`S ⊆ ℝⁿ` is a connected analytic submanifold on which `disc(f)` and `lc(f)` are lex-least invariant
and at no point of which `f` vanishes identically. Then `f` has an analytic Lazard delineation `D`
on `S` (each root function is `AnalyticOnSubmanifold d _ S`), and `f` is lex-least invariant on
every Lazard section and sector over `S`. -/
theorem brownMcCallum_analytic_delineable {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} {S : Set (Fin n → ℝ)}
    (hdeg : 0 < (toPolyLast f).natDegree)
    (hdiscr : (toPolyLast f).discr ≠ 0)
    (hS : IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hdiscr_eq : IsLexLeastInvariant (toPolyLast f).discr S)
    (hlead_eq : IsLexLeastInvariant (toPolyLast f).leadingCoeff S)
    (hno : ∀ α ∈ S, ¬ HasCurtainAt f {α}) :
    ∃ D : LazardDelineation (fun _ : Unit ↦ f) S,
      (∀ i : Fin D.count, ∃ r : (Fin n → ℝ) → ℝ,
        AnalyticOnSubmanifold d r S ∧ ∀ x : S, r x.1 = D.root i x) ∧
      (∀ (i : Fin D.count) (z z' : S × ℝ),
        z ∈ sectionSet D.root i → z' ∈ sectionSet D.root i →
        lexLeastVal f (Fin.snoc z.1.1 z.2) = lexLeastVal f (Fin.snoc z'.1.1 z'.2)) ∧
      (∀ (j : Fin (D.count + 1)) (z z' : S × ℝ),
        z ∈ sectorSet D.root j → z' ∈ sectorSet D.root j →
        lexLeastVal f (Fin.snoc z.1.1 z.2) = lexLeastVal f (Fin.snoc z'.1.1 z'.2)) := by
  have hlead : (toPolyLast f).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hdeg)
  have hno' : ∀ α ∈ S, ¬ HasCurtainAt (ofPolyLast (toPolyLast f)) {α} := by
    simpa only [ofPolyLast_toPolyLast] using hno
  obtain ⟨D⟩ := isLazardDelineable_iff.mp <| nonempty_lazardDelineation_of_no_curtain hS hconn
    hdiscr hlead hdiscr_eq hlead_eq hno'
  rw [ofPolyLast_toPolyLast] at D
  refine ⟨D, fun i ↦ ?_, fun i z z' hz hz' ↦ D.lazardValuation_snoc_eq_of_mem_sectionSet () hz hz',
    fun j z z' hz hz' ↦ D.lazardValuation_snoc_eq_of_mem_sectorSet () hz hz'⟩
  let r : (Fin n → ℝ) → ℝ := Function.extend Subtype.val (D.root i) 0
  have hr (x : S) : r x.1 = D.root i x := Subtype.val_injective.extend_apply _ _ x
  exact ⟨r, D.analyticOnSubmanifold_root hS i hr, hr⟩

end Papers.arxiv_2302_05813
