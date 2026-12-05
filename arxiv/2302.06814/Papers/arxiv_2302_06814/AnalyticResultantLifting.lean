module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Zak P. Tonks, Ali K.
   Uncu, "A Poly-algorithmic Approach to Quantifier Elimination", arXiv:2302.06814,
   https://arxiv.org/abs/2302.06814. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06814.Curtains
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.RingTheory.Polynomial.IrreducibleBasis.Basic
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.Analysis.MvPolynomial.Lazard.PreparedRoots
import TauCeti.Analysis.Polynomial.Puiseux.Lazard
import TauCeti.Geometry.RealAlgebraic.LazardInvariant
import TauCeti.Geometry.RealAlgebraic.Projection.Lazard.Lifting
import TauCeti.Geometry.RealAlgebraic.Stack.Lazard.IrreducibleBasis
import TauCeti.RingTheory.MvPolynomial.Lazard.Lift
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Topology.Algebra.MvPolynomial.Lazard

/-!
# Analytic Equational-Constraint Lazard Resultant Lifting

The analytic Puiseux–resultant lifting engine for Theorem 1 (`thm:point-curtains`,
`main.tex:353-354`) of Davenport–Tonks–Uncu (`arXiv:2302.06814`).

## Main results

- `signInvariant_on_sectionSet_of_irreducible_resultant_lazardValuation_eq`: over a connected
  analytic submanifold `S ⊆ ℝⁿ` where an irreducible polynomial `p` does not nullify and
  `p.leadingCoeff`, `p.trailingCoeff`, `p.discr`, and `p.resultant g` have constant Lazard
  valuations, `g` is `SignInvariant` on every section of `p`'s `LazardDelineation`.
- `exists_lazardDelineation_ec_signInvariant`: general equational-constraint lifting over any
  connected non-nullified analytic submanifold `S` on which `ecLazardProjection` (`P_L^{{f}}`)
  has constant Lazard valuation, producing a `LazardDelineation` of `{f}` whose sections
  satisfy `f = 0` and are `SignInvariant` for every `g ∈ A`, and whose sectors satisfy `f ≠ 0`.
-/

public section

open Filter Finsupp Function Metric MvPolynomial Set Topology

namespace Papers.arxiv_2302_06814

private theorem analyticAt_finset_sum' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} {x : E} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (analyticAt_const (𝕜 := ℂ) (v := (0 : ℂ)))
  | insert a s has ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) =
        fun y ↦ f a y + ∑ i ∈ s, f i y := by
      funext y; exact Finset.sum_insert has
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem analyticAt_finset_prod' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} {x : E} (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)))
  | insert a s has ih =>
    have hprod : (fun y ↦ ∏ i ∈ insert a s, f i y) =
        fun y ↦ f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert has
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousAt_finset_prod' {E : Type*} [TopologicalSpace E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} {x : E} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | insert a s has ih =>
    have hprod : (fun y ↦ ∏ i ∈ insert a s, f i y) =
        fun y ↦ f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert has
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Upper semicontinuity of the vanishing order `y ↦ H(z, y)` at `y = 0` for a parameterized
complex analytic function `H : E × ℂ → ℂ`. -/
private theorem eventually_analyticOrderAt_le_of_analyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {H : E × ℂ → ℂ} {z₀ : E} (hH : AnalyticAt ℂ H (z₀, 0)) {m : ℕ}
    (hm : analyticOrderAt (fun y ↦ H (z₀, y)) 0 = m) :
    ∀ᶠ z in 𝓝 z₀, analyticOrderAt (fun y ↦ H (z, y)) 0 ≤ m := by
  obtain ⟨U, hUsub, hUopen, hUmem⟩ := _root_.mem_nhds_iff.mp hH.eventually_analyticAt
  have hH_cd : ContDiffOn ℂ ⊤ H U := fun p hp ↦ (hUsub hp).contDiffAt.contDiffWithinAt
  have hderiv_ev : ∀ᶠ z in 𝓝 z₀,
      iteratedDeriv m (fun y ↦ H (z, y)) 0 =
        iteratedFDeriv ℂ m H (z, 0) (fun _ ↦ ((0 : E), (1 : ℂ))) := by
    have hmem_z : ∀ᶠ z in 𝓝 z₀, (z, (0 : ℂ)) ∈ U :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hUopen.mem_nhds hUmem)
    filter_upwards [hmem_z] with z hzU
    let L : ℂ →L[ℂ] E × ℂ := ContinuousLinearMap.inr ℂ E ℂ
    let g_shift : E × ℂ → ℂ := fun p ↦ H ((z, (0 : ℂ)) + p)
    let V : Set (E × ℂ) := (fun p : E × ℂ ↦ (z, (0 : ℂ)) + p) ⁻¹' U
    have hVopen : IsOpen V := hUopen.preimage (continuous_const.add continuous_id)
    have h0V : ((0 : E), (0 : ℂ)) ∈ V := by simpa [V] using hzU
    have hg_cd : ContDiffOn ℂ ⊤ g_shift V :=
      hH_cd.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hp ↦ hp)
    have hLVopen : IsOpen (L ⁻¹' V) := hVopen.preimage L.continuous
    have h0LV : (0 : ℂ) ∈ L ⁻¹' V := by simpa [L] using h0V
    have hcomp : (fun y : ℂ ↦ H (z, y)) = g_shift ∘ L := by
      funext y
      simp [g_shift, L]
    rw [hcomp, iteratedDeriv_eq_iteratedFDeriv,
      ← iteratedFDerivWithin_of_isOpen m hLVopen h0LV,
      L.iteratedFDerivWithin_comp_right hg_cd hVopen.uniqueDiffOn hLVopen.uniqueDiffOn
        (by simpa [L] using h0V) (by simp : (m : WithTop ℕ∞) ≤ ⊤),
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDerivWithin_of_isOpen m hVopen (by simpa [L] using h0V)]
    simp only [L, ContinuousLinearMap.inr_apply, map_zero]
    rw [iteratedFDeriv_comp_add_left]
    simp
  have hcont_fderiv : ContinuousAt (iteratedFDeriv ℂ m H) (z₀, (0 : ℂ)) :=
    (hH.contDiffAt (n := ⊤)).continuousAt_iteratedFDeriv le_top
  have hcont_rhs : ContinuousAt
      (fun z : E ↦ iteratedFDeriv ℂ m H (z, 0) (fun _ ↦ ((0 : E), (1 : ℂ)))) z₀ := by
    have heval : Continuous (fun L : ContinuousMultilinearMap ℂ (fun _ : Fin m ↦ E × ℂ) ℂ ↦
        L (fun _ ↦ ((0 : E), (1 : ℂ)))) :=
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin m ↦ E × ℂ) ℂ
        (fun _ ↦ ((0 : E), (1 : ℂ)))).continuous
    have hpair : ContinuousAt (fun z : E ↦ (z, (0 : ℂ))) z₀ :=
      continuousAt_id.prodMk continuousAt_const
    exact heval.continuousAt.comp (hcont_fderiv.comp_of_eq hpair rfl)
  have hne0 : iteratedFDeriv ℂ m H (z₀, 0) (fun _ ↦ ((0 : E), (1 : ℂ))) ≠ 0 := by
    rw [← hderiv_ev.self_of_nhds]
    exact ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
      hH.eventually_analyticAt_curry_right.self_of_nhds).mp hm).2
  filter_upwards [hderiv_ev, hcont_rhs.eventually_ne hne0, hH.eventually_analyticAt_curry_right]
    with z hz_eq hzne hHz
  rw [← hz_eq] at hzne
  by_contra hgt
  push Not at hgt
  have hge : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun y ↦ H (z, y)) 0 :=
    Order.add_one_le_of_lt hgt
  have hzero := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hHz).mp hge m
    (Nat.lt_succ_self m)
  exact hzne hzero

/-- Resultant of a completely split polynomial `L * ∏ (X - rᵢ)` with any polynomial `G` of
degree at most `k`. -/
private theorem resultant_C_mul_prod_X_sub_C_left {m k : ℕ} (L : ℂ) (r : Fin m → ℂ)
    (G : Polynomial ℂ) (hG : G.natDegree ≤ k) :
    (Polynomial.C L * ∏ i : Fin m, (Polynomial.X - Polynomial.C (r i))).resultant G m k =
      L ^ k * ∏ i : Fin m, G.eval (r i) := by
  rw [Polynomial.resultant_C_mul_left]
  congr 1
  have hmon : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      (Polynomial.X - Polynomial.C (r i)).Monic := fun i _ ↦ Polynomial.monic_X_sub_C (r i)
  have hdeg : (∏ i : Fin m, (Polynomial.X - Polynomial.C (r i))).natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
    simp
  have hlc : (∏ i : Fin m, (Polynomial.X - Polynomial.C (r i)).leadingCoeff) ≠ 0 := by
    simp [Polynomial.leadingCoeff_X_sub_C]
  have hprod := Polynomial.resultant_prod_left Finset.univ
    (fun i : Fin m ↦ Polynomial.X - Polynomial.C (r i)) G k hlc hG
  rw [hdeg] at hprod
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left (g := G) (n := k) (r i) hG]

/-- Analytic `analyticOrderAt` of `y ↦ y ^ N * u y` when `u` is analytic and nonzero at `0`. -/
private theorem analyticOrderAt_pow_mul_unit {N : ℕ} {u : ℂ → ℂ}
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0) :
    analyticOrderAt (fun y : ℂ ↦ y ^ N * u y) 0 = N := by
  have hpow : analyticOrderAt (fun y : ℂ ↦ y ^ N) 0 = N := by
    have h0 := analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := 0) (n := N)
    have hfun : (fun y : ℂ ↦ y ^ N) = ((· - (0 : ℂ)) ^ N) := by
      funext y; simp
    rw [hfun]
    exact h0
  have hmul : analyticOrderAt ((fun y : ℂ ↦ y ^ N) * u) 0 =
      analyticOrderAt (fun y : ℂ ↦ y ^ N) 0 + analyticOrderAt u 0 :=
    analyticOrderAt_mul (analyticAt_id.pow N) hu
  change analyticOrderAt ((fun y : ℂ ↦ y ^ N) * u) 0 = N
  rw [hmul, hpow, hu.analyticOrderAt_eq_zero.mpr hu0, add_zero]

/-- **Core analytic resultant lifting lemma (nonzero constant term)**:
Let `p, g ∈ (ℝ[X₀, …, X_{n-1}])[Y]` with `p ≠ 0`, `p.coeff 0 ≠ 0`, `p.discr ≠ 0`, and
`p.resultant g ≠ 0`. Over a connected analytic submanifold `S ⊆ ℝⁿ` on which `p.leadingCoeff`,
`p.coeff 0`, `p.discr`, and `p.resultant g` have constant Lazard valuations, if `p` does not
nullify on `S`, then `g` is `SignInvariant` on every section of `p`'s `LazardDelineation`
over `S`. -/
private theorem signInvariant_on_sectionSet_of_resultant_lazardValuation_eq_of_coeff_zero_ne_zero
    {n d : ℕ} {S : Set (Fin n → ℝ)}
    (p g : Polynomial (MvPolynomial (Fin n) ℝ))
    (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hp : p ≠ 0) (hconst : p.coeff 0 ≠ 0) (hdiscr : p.discr ≠ 0)
    (hres_ne : p.resultant g ≠ 0)
    (hlead_eq : ∀ x ∈ S, ∀ y ∈ S,
      p.leadingCoeff.lazardValuation x = p.leadingCoeff.lazardValuation y)
    (hconst_eq : ∀ x ∈ S, ∀ y ∈ S,
      (p.coeff 0).lazardValuation x = (p.coeff 0).lazardValuation y)
    (hdiscr_eq : ∀ x ∈ S, ∀ y ∈ S,
      p.discr.lazardValuation x = p.discr.lazardValuation y)
    (hres_eq : ∀ x ∈ S, ∀ y ∈ S,
      (p.resultant g).lazardValuation x = (p.resultant g).lazardValuation y)
    (D : TauCeti.LazardDelineation (fun _ : Unit ↦ (lastVarEquiv n).symm p) S)
    (i : Fin D.count) :
    TauCeti.SignInvariant
      (fun z : S × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) ((lastVarEquiv n).symm g))
      (TauCeti.sectionSet D.root i) := by
  classical
  let G : MvPolynomial (Fin (n + 1)) ℝ := (lastVarEquiv n).symm g
  let evalSec : S → ℝ := fun x ↦ MvPolynomial.eval (Fin.snoc x.1 (D.root i x)) G
  rw [TauCeti.sectionSet_eq_range, ← Set.image_univ, TauCeti.signInvariant_image]
  change TauCeti.SignInvariant evalSec Set.univ
  have : PreconnectedSpace S := Subtype.preconnectedSpace hconn
  have hS_preconn : IsPreconnected (Set.univ : Set S) := isPreconnected_univ
  have hcont_evalSec : Continuous evalSec := by
    have hsnoc : Continuous (fun x : S ↦ Fin.snoc (α := fun _ ↦ ℝ) x.1 (D.root i x)) := by
      rw [continuous_pi_iff]
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa using D.continuous_root i
      · intro k
        have hcomp : (fun x : S ↦ Fin.snoc (α := fun _ ↦ ℝ) x.1 (D.root i x) k.castSucc) =
            (fun y : Fin n → ℝ ↦ y k) ∘ Subtype.val := by
          funext x; simp
        rw [hcomp]
        exact (continuous_apply k).comp continuous_subtype_val
    exact (MvPolynomial.continuous_eval G).comp hsnoc
  -- By connectedness, it suffices to show `evalSec x = 0` is locally constant on `S`.
  suffices hloc : ∀ x₀ : S, ∀ᶠ x in 𝓝 x₀, (evalSec x = 0 ↔ evalSec x₀ = 0) by
    have hopen1 : IsOpen {x : S | evalSec x = 0} := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      exact (hloc y).mono fun z hz ↦ hz.mpr hy
    have hopen2 : IsOpen {x : S | evalSec x ≠ 0} := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      exact (hloc y).mono fun z hz ↦ hz.not.mpr hy
    have hclosed1 : IsClosed {x : S | evalSec x = 0} := by
      simpa [Set.compl_ofPred] using hopen2.isClosed_compl
    have hclopen : IsClopen {x : S | evalSec x = 0} := ⟨hclosed1, hopen1⟩
    have hconst_zero : ∀ x : S, ∀ y : S, evalSec x = 0 ↔ evalSec y = 0 := by
      rcases isClopen_iff.mp hclopen with hempty | huniv
      · intro x y
        have hx : evalSec x ≠ 0 := fun h ↦ by
          have : x ∈ (∅ : Set S) := hempty ▸ h
          exact this
        have hy : evalSec y ≠ 0 := fun h ↦ by
          have : y ∈ (∅ : Set S) := hempty ▸ h
          exact this
        exact ⟨fun h ↦ (hx h).elim, fun h ↦ (hy h).elim⟩
      · intro x y
        have hx : evalSec x = 0 := by
          have : x ∈ {z : S | evalSec z = 0} := huniv.symm ▸ trivial
          exact this
        have hy : evalSec y = 0 := by
          have : y ∈ {z : S | evalSec z = 0} := huniv.symm ▸ trivial
          exact this
        exact ⟨fun _ ↦ hy, fun _ ↦ hx⟩
    exact hS_preconn.signInvariant_of_eq_zero_iff hcont_evalSec.continuousOn
      (fun x _ y _ ↦ hconst_zero x y)
  -- Local proof at `x₀ : S` using analytic chart coordinates and Puiseux Laurent branches.
  intro x₀
  obtain ⟨ch, hx₀ch, hch⟩ := hS.exists_isAnalyticChart x₀ x₀.2
  let a : Fin d → ℝ := TauCeti.firstCoords ℝ n d (ch x₀)
  let φ : (Fin d → ℝ) → Fin n → ℝ := fun u ↦ ch.symm (TauCeti.firstCoords ℝ d n u)
  have hφ : AnalyticAt ℝ φ a := hch.analyticAt_symm_firstCoords hx₀ch x₀.2
  have hφS : ∀ᶠ u in 𝓝 a, φ u ∈ S :=
    (hch.eventually_symm_firstCoords_mem hx₀ch x₀.2).mono fun _ hu ↦ hu.2
  have hφa : φ a = x₀.1 := hch.symm_firstCoords_firstCoords_apply hx₀ch x₀.2
  have hlead_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  obtain ⟨vLead, hvLead⟩ := MvPolynomial.exists_lazardValuation_eq hlead_ne x₀.1
  obtain ⟨vConst, hvConst⟩ := MvPolynomial.exists_lazardValuation_eq hconst x₀.1
  obtain ⟨vDiscr, hvDiscr⟩ := MvPolynomial.exists_lazardValuation_eq hdiscr x₀.1
  obtain ⟨vRes, hvRes⟩ := MvPolynomial.exists_lazardValuation_eq hres_ne x₀.1
  let P4 : Fin 4 → MvPolynomial (Fin n) ℝ := ![p.leadingCoeff, p.coeff 0, p.discr, p.resultant g]
  let v4 : Fin 4 → Fin n →₀ ℕ := ![vLead, vConst, vDiscr, vRes]
  have hval4 : ∀ j : Fin 4, ∀ᶠ u in 𝓝 a, (P4 j).lazardValuation (φ u) = toLex (v4 j) := by
    intro j
    fin_cases j
    · exact hφS.mono fun u hu ↦ (hlead_eq (φ u) hu x₀.1 x₀.2).trans hvLead
    · exact hφS.mono fun u hu ↦ (hconst_eq (φ u) hu x₀.1 x₀.2).trans hvConst
    · exact hφS.mono fun u hu ↦ (hdiscr_eq (φ u) hu x₀.1 x₀.2).trans hvDiscr
    · exact hφS.mono fun u hu ↦ (hres_eq (φ u) hu x₀.1 x₀.2).trans hvRes
  let q : MvPolynomial (Fin n) (Polynomial ℝ) :=
    MvPolynomial.optionEquivRight ℝ (Fin n) ((MvPolynomial.optionEquivLeft ℝ (Fin n)).symm p)
  obtain ⟨ρ, hρ, Φ, c, hc, hΦ, hreal, _, u4, hu4, hforms4, _⟩ :=
    TauCeti.exists_complexification_isLazardEvaluator_analytic_units P4 hφ v4 hval4
      (MvPolynomial.finite_range_lazardExponent q)
  let z₀ : Fin d → ℂ := fun j ↦ (a j : ℂ)
  let F_def : (Fin d → ℂ) × ℂ → Polynomial ℂ := fun b ↦
    p.map (MvPolynomial.eval₂Hom Complex.ofRealHom (fun j ↦ Φ b.1 j + b.2 ^ c j))
  have hL (b) (hb : b ∈ ball z₀ ρ ×ˢ ball (0 : ℂ) ρ) :
      (F_def b).coeff p.natDegree = b.2 ^ Finsupp.weight c vLead * u4 0 b := by
    simp only [F_def, Polynomial.coeff_map, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_eq_eval_map]
    simpa [P4, v4] using (hforms4 b hb 0).2
  have hC (b) (hb : b ∈ ball z₀ ρ ×ˢ ball (0 : ℂ) ρ) :
      (F_def b).coeff 0 = b.2 ^ Finsupp.weight c vConst * u4 1 b := by
    simp only [F_def, Polynomial.coeff_map, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_eq_eval_map]
    simpa [P4, v4] using (hforms4 b hb 1).2
  have hnz (b) (hb : b ∈ ball z₀ ρ ×ˢ (ball (0 : ℂ) ρ \ {0})) (k : Fin 4) :
      MvPolynomial.eval₂ Complex.ofRealHom (fun j ↦ Φ b.1 j + b.2 ^ c j) (P4 k) ≠ 0 := by
    rw [MvPolynomial.eval₂_eq_eval_map, (hforms4 b ⟨hb.1, hb.2.1⟩ k).2]
    exact mul_ne_zero (pow_ne_zero _ hb.2.2) (hforms4 b ⟨hb.1, hb.2.1⟩ k).1
  have hdeg (b) (hb : b ∈ ball z₀ ρ ×ˢ (ball (0 : ℂ) ρ \ {0})) :
      (F_def b).natDegree = p.natDegree := by
    refine Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ ?_
    simpa only [P4, Matrix.cons_val_zero, MvPolynomial.coe_eval₂Hom] using hnz b hb 0
  have hD_nz (b) (hb : b ∈ ball z₀ ρ ×ˢ (ball (0 : ℂ) ρ \ {0})) : (F_def b).discr ≠ 0 := by
    rw [Polynomial.discr_map_of_natDegree_eq _ (hdeg b hb)]
    simpa only [P4, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      MvPolynomial.coe_eval₂Hom] using hnz b hb 2
  have hcoord (j : Fin n) : AnalyticOnNhd ℂ (fun b : (Fin d → ℂ) × ℂ ↦ Φ b.1 j + b.2 ^ c j)
      (ball z₀ ρ ×ˢ ball (0 : ℂ) ρ) := fun b hb ↦
    (((analyticAt_pi_iff.1 (hΦ b.1 hb.1)) j).comp analyticAt_fst).add (analyticAt_snd.pow (c j))
  let : ContractibleSpace (ball z₀ ρ) := (convex_ball z₀ ρ).contractibleSpace ⟨z₀, mem_ball_self hρ⟩
  let : SimplyConnectedSpace (ball z₀ ρ) := SimplyConnectedSpace.ofContractible _
  obtain ⟨R, hR, hfit, r, _, _, _, hfac, e_exp, w, _, hw, hw0, hform⟩ :=
    TauCeti.Polynomial.exists_analyticOnNhd_nonmonic_laurent isOpen_ball hρ
      (fun l _ ↦ by
        simpa only [F_def, Polynomial.coeff_map, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_eq_eval_map, MvPolynomial.aeval_eq_eval] using
          AnalyticOnNhd.aeval_mvPolynomial hcoord ((p.coeff l).map Complex.ofRealHom))
      hdeg hD_nz (hu4 0) (fun b hb ↦ (hforms4 b hb 0).1)
      (hu4 1) (fun b hb ↦ (hforms4 b hb 1).1) hL hC
  -- Step 1: Build pole-cleared analytic factors `H_tilde j (z, y)` for `g` along each branch `r j`.
  let mFact := p.natDegree.factorial
  have hmFact_pos : 0 < mFact := Nat.factorial_pos _
  let kDeg := g.natDegree
  let N : Fin p.natDegree → ℕ := fun j ↦ kDeg * (-e_exp j).toNat
  let ψ : (Fin d → ℂ) × ℂ → MvPolynomial (Fin n) ℝ →+* ℂ := fun b ↦
    MvPolynomial.eval₂Hom Complex.ofRealHom (fun l ↦ Φ b.1 l + b.2 ^ (mFact * c l))
  let H_tilde : Fin p.natDegree → (Fin d → ℂ) × ℂ → ℂ := fun j b ↦
    ∑ l ∈ Finset.range (kDeg + 1),
      ψ b (g.coeff l) * b.2 ^ (N j + l * e_exp j).toNat * (w j b) ^ l
  have hsubmem : ∀ b ∈ ball z₀ ρ ×ˢ ball (0 : ℂ) R,
      (b.1, b.2 ^ mFact) ∈ ball z₀ ρ ×ˢ ball (0 : ℂ) ρ := by
    intro b hb
    refine ⟨hb.1, ?_⟩
    rw [mem_ball_zero_iff, norm_pow]
    have hbn : ‖b.2‖ < R := mem_ball_zero_iff.mp hb.2
    exact (pow_lt_pow_left₀ hbn (norm_nonneg _) hmFact_pos.ne').trans_le hfit
  have hcoord_fact (l : Fin n) :
      AnalyticOnNhd ℂ (fun b : (Fin d → ℂ) × ℂ ↦ Φ b.1 l + b.2 ^ (mFact * c l))
        (ball z₀ ρ ×ˢ ball (0 : ℂ) R) := fun b hb ↦
    (((analyticAt_pi_iff.1 (hΦ b.1 hb.1)) l).comp analyticAt_fst).add
      (analyticAt_snd.pow (mFact * c l))
  have hH_analytic : ∀ j : Fin p.natDegree,
      AnalyticOnNhd ℂ (H_tilde j) (ball z₀ ρ ×ˢ ball (0 : ℂ) R) := by
    intro j b hb
    refine analyticAt_finset_sum' (Finset.range (kDeg + 1)) fun l _ ↦ ?_
    have hcoeff : AnalyticAt ℂ (fun b' ↦ ψ b' (g.coeff l)) b := by
      have : (fun b' : (Fin d → ℂ) × ℂ ↦ ψ b' (g.coeff l)) =
          fun b' ↦ MvPolynomial.aeval (fun s ↦ Φ b'.1 s + b'.2 ^ (mFact * c s))
            ((g.coeff l).map Complex.ofRealHom) := by
        funext b'
        dsimp only [ψ]
        rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq_eval_map, MvPolynomial.aeval_eq_eval]
      rw [this]
      exact (AnalyticOnNhd.aeval_mvPolynomial hcoord_fact ((g.coeff l).map Complex.ofRealHom)) b hb
    exact (hcoeff.mul (analyticAt_snd.pow _)).mul ((hw j b hb).pow l)
  have hexp_nonneg : ∀ (j : Fin p.natDegree) (l : ℕ), l ≤ kDeg → 0 ≤ (N j : ℤ) + l * e_exp j := by
    intro j l hl
    dsimp only [N]
    by_cases he : 0 ≤ e_exp j
    · positivity
    · push Not at he
      have htn : ((-e_exp j).toNat : ℤ) = -e_exp j := Int.toNat_of_nonneg (by omega)
      have h1 : ((kDeg * (-e_exp j).toNat : ℕ) : ℤ) = (kDeg : ℤ) * (-e_exp j) := by
        rw [Nat.cast_mul, htn]
      rw [h1]
      nlinarith
  -- Step 2: Resultant product identity on `ball z₀ ρ ×ˢ ball 0 R`.
  have hH_eq_eval : ∀ (j : Fin p.natDegree) (b : (Fin d → ℂ) × ℂ),
      b ∈ ball z₀ ρ ×ˢ (ball (0 : ℂ) R \ {0}) →
      H_tilde j b = b.2 ^ N j * (g.map (ψ b)).eval (r j b) := by
    intro j b hb
    have hb2 : b.2 ≠ 0 := hb.2.2
    rw [Polynomial.eval_eq_sum_range' (n := kDeg + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_le : l ≤ kDeg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hpow_l : (b.2 ^ e_exp j) ^ l = b.2 ^ ((l : ℤ) * e_exp j) := by
      rw [← zpow_natCast (b.2 ^ e_exp j) l, ← zpow_mul, mul_comm]
    rw [Polynomial.coeff_map, hform b hb j, mul_pow, hpow_l]
    have hpow_z : b.2 ^ (N j + l * e_exp j).toNat =
        b.2 ^ (N j : ℤ) * b.2 ^ ((l : ℤ) * e_exp j) := by
      have hto : ((N j + l * e_exp j).toNat : ℤ) = (N j : ℤ) + (l : ℤ) * e_exp j :=
        Int.toNat_of_nonneg (hexp_nonneg j l hl_le)
      rw [← zpow_add₀ hb2, ← zpow_natCast b.2 (N j + l * e_exp j).toNat, hto]
    rw [hpow_z, zpow_natCast]
    ring
  have hprod_id : ∀ b ∈ ball z₀ ρ ×ˢ ball (0 : ℂ) R,
      b.2 ^ (∑ j : Fin p.natDegree, N j + mFact * Finsupp.weight c vRes) *
        u4 3 (b.1, b.2 ^ mFact) =
      b.2 ^ (kDeg * (mFact * Finsupp.weight c vLead)) *
        (u4 0 (b.1, b.2 ^ mFact)) ^ kDeg * ∏ j : Fin p.natDegree, H_tilde j b := by
    rintro ⟨b1, b2⟩ hb
    have hpunct : ∀ y ∈ ball (0 : ℂ) R \ {0},
        y ^ (∑ j : Fin p.natDegree, N j + mFact * Finsupp.weight c vRes) *
          u4 3 (b1, y ^ mFact) =
        y ^ (kDeg * (mFact * Finsupp.weight c vLead)) *
          (u4 0 (b1, y ^ mFact)) ^ kDeg * ∏ j : Fin p.natDegree, H_tilde j (b1, y) := by
      intro y hy
      have hb' : (b1, y) ∈ ball z₀ ρ ×ˢ (ball (0 : ℂ) R \ {0}) := ⟨hb.1, hy⟩
      have hsub' : (b1, y ^ mFact) ∈ ball z₀ ρ ×ˢ ball (0 : ℂ) ρ := hsubmem (b1, y) ⟨hb.1, hy.1⟩
      have hres_eval : ψ (b1, y) (p.resultant g) =
          y ^ (mFact * Finsupp.weight c vRes) * u4 3 (b1, y ^ mFact) := by
        have h3 := (hforms4 (b1, y ^ mFact) hsub' 3).2
        simp only [P4, v4, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          ← MvPolynomial.eval₂_eq_eval_map] at h3
        simpa only [ψ, MvPolynomial.coe_eval₂Hom, ← pow_mul] using h3
      have hlead_eval : ψ (b1, y) p.leadingCoeff =
          y ^ (mFact * Finsupp.weight c vLead) * u4 0 (b1, y ^ mFact) := by
        have h0 := (hforms4 (b1, y ^ mFact) hsub' 0).2
        simp only [P4, v4, Matrix.cons_val_zero, ← MvPolynomial.eval₂_eq_eval_map] at h0
        simpa only [ψ, MvPolynomial.coe_eval₂Hom, ← pow_mul] using h0
      have hsplit : p.map (ψ (b1, y)) =
          Polynomial.C (ψ (b1, y) p.leadingCoeff) *
            ∏ j : Fin p.natDegree, (Polynomial.X - Polynomial.C (r j (b1, y))) := by
        simpa only [ψ, F_def, Polynomial.coeff_map, Polynomial.coeff_natDegree,
          MvPolynomial.coe_eval₂Hom, ← pow_mul] using (hfac (b1, y) hb').2
      have hres_prod : ψ (b1, y) (p.resultant g) =
          (ψ (b1, y) p.leadingCoeff) ^ kDeg *
            ∏ j : Fin p.natDegree, (g.map (ψ (b1, y))).eval (r j (b1, y)) := by
        have hmap := Polynomial.resultant_map_map (f := p) (g := g)
          (m := p.natDegree) (n := kDeg) (ψ (b1, y))
        rw [← hmap, hsplit]
        exact resultant_C_mul_prod_X_sub_C_left _ _ _ Polynomial.natDegree_map_le
      calc y ^ (∑ j : Fin p.natDegree, N j + mFact * Finsupp.weight c vRes) *
              u4 3 (b1, y ^ mFact)
          = y ^ (∑ j : Fin p.natDegree, N j) * ψ (b1, y) (p.resultant g) := by
            rw [hres_eval, pow_add]; ring
        _ = y ^ (∑ j : Fin p.natDegree, N j) * ((ψ (b1, y) p.leadingCoeff) ^ kDeg *
              ∏ j : Fin p.natDegree, (g.map (ψ (b1, y))).eval (r j (b1, y))) := by
            rw [hres_prod]
        _ = (ψ (b1, y) p.leadingCoeff) ^ kDeg *
              ∏ j : Fin p.natDegree, (y ^ N j * (g.map (ψ (b1, y))).eval (r j (b1, y))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
        _ = y ^ (kDeg * (mFact * Finsupp.weight c vLead)) *
              (u4 0 (b1, y ^ mFact)) ^ kDeg * ∏ j : Fin p.natDegree, H_tilde j (b1, y) := by
            rw [hlead_eval, mul_pow, ← pow_mul, mul_comm (mFact * Finsupp.weight c vLead) kDeg]
            congr 1
            refine Finset.prod_congr rfl fun j _ ↦ (hH_eq_eval j (b1, y) hb').symm
    by_cases hb2 : b2 = 0
    · subst hb2
      have hsub0 : (b1, (0 : ℂ)) ∈ ball z₀ ρ ×ˢ ball (0 : ℂ) ρ := ⟨hb.1, mem_ball_self hρ⟩
      have hpow0 : (0 : ℂ) ^ mFact = 0 := zero_pow hmFact_pos.ne'
      have hcontL : ContinuousAt (fun y : ℂ ↦
          y ^ (∑ j : Fin p.natDegree, N j + mFact * Finsupp.weight c vRes) *
            u4 3 (b1, y ^ mFact)) 0 := by
        refine (continuousAt_id.pow _).mul ?_
        have hpair : ContinuousAt (fun y : ℂ ↦ (b1, y ^ mFact)) 0 :=
          continuousAt_const.prodMk (continuousAt_id.pow mFact)
        exact ((hu4 3 (b1, 0) hsub0).continuousAt).comp_of_eq hpair (by simp [hpow0])
      have hcontR : ContinuousAt (fun y : ℂ ↦
          y ^ (kDeg * (mFact * Finsupp.weight c vLead)) *
            (u4 0 (b1, y ^ mFact)) ^ kDeg * ∏ j : Fin p.natDegree, H_tilde j (b1, y)) 0 := by
        refine ((continuousAt_id.pow _).mul ?_).mul ?_
        · have hpair : ContinuousAt (fun y : ℂ ↦ (b1, y ^ mFact)) 0 :=
            continuousAt_const.prodMk (continuousAt_id.pow mFact)
          exact (((hu4 0 (b1, 0) hsub0).continuousAt).comp_of_eq hpair (by simp [hpow0])).pow kDeg
        · refine continuousAt_finset_prod' Finset.univ fun j _ ↦ ?_
          exact (hH_analytic j (b1, 0) ⟨hb.1, mem_ball_self hR⟩).continuousAt.comp
            (continuousAt_const.prodMk continuousAt_id)
      have hev : (fun y : ℂ ↦
          y ^ (∑ j : Fin p.natDegree, N j + mFact * Finsupp.weight c vRes) *
            u4 3 (b1, y ^ mFact)) =ᶠ[𝓝[≠] (0 : ℂ)]
          (fun y : ℂ ↦
            y ^ (kDeg * (mFact * Finsupp.weight c vLead)) *
              (u4 0 (b1, y ^ mFact)) ^ kDeg * ∏ j : Fin p.natDegree, H_tilde j (b1, y)) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hR), self_mem_nhdsWithin]
          with y hy hy0
        exact hpunct y ⟨hy, hy0⟩
      exact tendsto_nhds_unique
        (hcontL.continuousWithinAt.tendsto.congr' hev) hcontR.continuousWithinAt.tendsto
    · exact hpunct b2 ⟨hb.2, hb2⟩
  -- Step 3: Compare `analyticOrderAt` at `y = 0` for every `z ∈ ball z₀ ρ`.
  let A_ord : ℕ := ∑ j : Fin p.natDegree, N j + mFact * Finsupp.weight c vRes
  let B_ord : ℕ := kDeg * (mFact * Finsupp.weight c vLead)
  have hsum_ord : ∀ z ∈ ball z₀ ρ,
      (B_ord : ℕ∞) + ∑ j : Fin p.natDegree, analyticOrderAt (fun y ↦ H_tilde j (z, y)) 0 =
        A_ord := by
    intro z hz
    have hpow0 : (0 : ℂ) ^ mFact = 0 := zero_pow hmFact_pos.ne'
    have hsub0 : (z, (0 : ℂ)) ∈ ball z₀ ρ ×ˢ ball (0 : ℂ) ρ := ⟨hz, mem_ball_self hρ⟩
    have hpair_an : AnalyticAt ℂ (fun y : ℂ ↦ (z, y ^ mFact)) 0 :=
      analyticAt_const.prod (analyticAt_id.pow mFact)
    have hu3_an : AnalyticAt ℂ (fun y : ℂ ↦ u4 3 (z, y ^ mFact)) 0 :=
      (hu4 3 (z, 0) hsub0).comp_of_eq hpair_an (by simp [hpow0])
    have hu3_ne : u4 3 (z, (0 : ℂ) ^ mFact) ≠ 0 := by
      rw [hpow0]; exact (hforms4 (z, 0) hsub0 3).1
    have hu0_an : AnalyticAt ℂ (fun y : ℂ ↦ (u4 0 (z, y ^ mFact)) ^ kDeg) 0 :=
      ((hu4 0 (z, 0) hsub0).comp_of_eq hpair_an (by simp [hpow0])).pow kDeg
    have hu0_ne : (u4 0 (z, (0 : ℂ) ^ mFact)) ^ kDeg ≠ 0 := by
      rw [hpow0]; exact pow_ne_zero kDeg (hforms4 (z, 0) hsub0 0).1
    have hH_slice : ∀ j : Fin p.natDegree, AnalyticAt ℂ (fun y ↦ H_tilde j (z, y)) 0 := fun j ↦
      (hH_analytic j (z, 0) ⟨hz, mem_ball_self hR⟩).comp (analyticAt_const.prod analyticAt_id)
    have hcongr : (fun y : ℂ ↦ y ^ A_ord * u4 3 (z, y ^ mFact)) =ᶠ[𝓝 (0 : ℂ)]
        (fun y : ℂ ↦ y ^ B_ord * (u4 0 (z, y ^ mFact)) ^ kDeg *
          ∏ j : Fin p.natDegree, H_tilde j (z, y)) := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hR] with y hy
      exact hprod_id (z, y) ⟨hz, hy⟩
    have hord_eq := analyticOrderAt_congr hcongr
    rw [analyticOrderAt_pow_mul_unit hu3_an hu3_ne] at hord_eq
    have hprod_an : AnalyticAt ℂ (fun y ↦ ∏ j : Fin p.natDegree, H_tilde j (z, y)) 0 :=
      analyticAt_finset_prod' Finset.univ fun j _ ↦ hH_slice j
    have hord_prod : analyticOrderAt (fun y ↦ ∏ j : Fin p.natDegree, H_tilde j (z, y)) 0 =
        ∑ j : Fin p.natDegree, analyticOrderAt (fun y ↦ H_tilde j (z, y)) 0 := by
      have hgen : ∀ s : Finset (Fin p.natDegree),
          analyticOrderAt (fun y ↦ ∏ j ∈ s, H_tilde j (z, y)) 0 =
            ∑ j ∈ s, analyticOrderAt (fun y ↦ H_tilde j (z, y)) 0 := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert j s hjs ih =>
          have h1 : (fun y ↦ ∏ l ∈ insert j s, H_tilde l (z, y)) =
              (fun y ↦ H_tilde j (z, y)) * (fun y ↦ ∏ l ∈ s, H_tilde l (z, y)) := by
            funext y; simp [Finset.prod_insert hjs]
          rw [h1, analyticOrderAt_mul (hH_slice j)
            (analyticAt_finset_prod' s fun l _ ↦ hH_slice l), ih, Finset.sum_insert hjs]
      exact hgen Finset.univ
    have hord_rhs : analyticOrderAt
        (fun y : ℂ ↦ y ^ B_ord * (u4 0 (z, y ^ mFact)) ^ kDeg *
          ∏ j : Fin p.natDegree, H_tilde j (z, y)) 0 =
        (B_ord : ℕ∞) + ∑ j : Fin p.natDegree, analyticOrderAt (fun y ↦ H_tilde j (z, y)) 0 := by
      have hB_an : AnalyticAt ℂ (fun y : ℂ ↦ y ^ B_ord * (u4 0 (z, y ^ mFact)) ^ kDeg) 0 :=
        (analyticAt_id.pow B_ord).mul hu0_an
      rw [show (fun y : ℂ ↦ y ^ B_ord * (u4 0 (z, y ^ mFact)) ^ kDeg *
          ∏ j : Fin p.natDegree, H_tilde j (z, y)) =
          (fun y : ℂ ↦ y ^ B_ord * (u4 0 (z, y ^ mFact)) ^ kDeg) *
          (fun y ↦ ∏ j : Fin p.natDegree, H_tilde j (z, y)) from rfl,
        analyticOrderAt_mul hB_an hprod_an,
        analyticOrderAt_pow_mul_unit hu0_an hu0_ne, hord_prod]
    rw [hord_rhs] at hord_eq
    exact hord_eq.symm
  -- Step 4: Upper semicontinuity + constant sum forces every `analyticOrderAt` to be locally
  -- constant near `z₀`.
  have hfin_z₀ : ∀ j : Fin p.natDegree,
      analyticOrderAt (fun y ↦ H_tilde j (z₀, y)) 0 ≠ ⊤ := by
    intro j htop
    have hsum := hsum_ord z₀ (mem_ball_self hρ)
    have hsum_top : (∑ l : Fin p.natDegree, analyticOrderAt (fun y ↦ H_tilde l (z₀, y)) 0) = ⊤ :=
      WithTop.sum_eq_top.mpr ⟨j, Finset.mem_univ j, htop⟩
    rw [hsum_top, add_top] at hsum
    exact ENat.top_ne_natCast A_ord hsum
  let d_ord : Fin p.natDegree → ℕ := fun j ↦ analyticOrderNatAt (fun y ↦ H_tilde j (z₀, y)) 0
  have hd_eq : ∀ j : Fin p.natDegree,
      analyticOrderAt (fun y ↦ H_tilde j (z₀, y)) 0 = d_ord j := fun j ↦
    (Nat.cast_analyticOrderNatAt (hfin_z₀ j)).symm
  have hev_ord_eq : ∀ᶠ z in 𝓝 z₀, ∀ j : Fin p.natDegree,
      analyticOrderAt (fun y ↦ H_tilde j (z, y)) 0 = d_ord j := by
    have hev_le : ∀ᶠ z in 𝓝 z₀, ∀ j : Fin p.natDegree,
        analyticOrderAt (fun y ↦ H_tilde j (z, y)) 0 ≤ d_ord j :=
      eventually_all.mpr fun j ↦
        eventually_analyticOrderAt_le_of_analyticAt
          (hH_analytic j (z₀, 0) ⟨mem_ball_self hρ, mem_ball_self hR⟩) (hd_eq j)
    filter_upwards [ball_mem_nhds z₀ hρ, hev_le] with z hz hle
    have hsum_z := hsum_ord z hz
    have hsum_z₀ := hsum_ord z₀ (mem_ball_self hρ)
    have hsum_eq : ∑ j : Fin p.natDegree, analyticOrderAt (fun y ↦ H_tilde j (z, y)) 0 =
        ∑ j : Fin p.natDegree, (d_ord j : ℕ∞) := by
      have h1 : (B_ord : ℕ∞) + ∑ j : Fin p.natDegree, analyticOrderAt (fun y ↦ H_tilde j (z, y)) 0 =
          (B_ord : ℕ∞) + ∑ j : Fin p.natDegree, (d_ord j : ℕ∞) := by
        rw [hsum_z, ← hsum_z₀]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ hd_eq j
      exact WithTop.add_left_cancel (ENat.natCast_ne_top B_ord) h1
    intro j
    by_contra hne
    have hlt : analyticOrderAt (fun y ↦ H_tilde j (z, y)) 0 < d_ord j :=
      lt_of_le_of_ne (hle j) hne
    have hsum_lt : ∑ l : Fin p.natDegree, analyticOrderAt (fun y ↦ H_tilde l (z, y)) 0 <
        ∑ l : Fin p.natDegree, (d_ord l : ℕ∞) := by
      have hsplit_z := Finset.add_sum_erase _ (fun l ↦ analyticOrderAt (fun y ↦ H_tilde l (z, y)) 0)
        (Finset.mem_univ j)
      have hsplit_d := Finset.add_sum_erase _ (fun l ↦ (d_ord l : ℕ∞)) (Finset.mem_univ j)
      rw [← hsplit_z, ← hsplit_d]
      have hrest : ∑ l ∈ Finset.univ.erase j, analyticOrderAt (fun y ↦ H_tilde l (z, y)) 0 ≤
          ∑ l ∈ Finset.univ.erase j, (d_ord l : ℕ∞) :=
        Finset.sum_le_sum fun l _ ↦ hle l
      have hfin_rest_d : ∑ l ∈ Finset.univ.erase j, (d_ord l : ℕ∞) ≠ ⊤ := by
        rw [← Nat.cast_sum]
        exact ENat.natCast_ne_top _
      have hfin_rest_z :
          ∑ l ∈ Finset.univ.erase j, analyticOrderAt (fun y ↦ H_tilde l (z, y)) 0 ≠ ⊤ :=
        ne_top_of_le_ne_top hfin_rest_d hrest
      exact ENat.add_lt_add_of_lt_of_le hfin_rest_z hlt hrest
    exact hsum_lt.ne hsum_eq
  -- Step 5: Connect `H_tilde j (ofReal ∘ u, 0)` to `g(φ u, r₀ j u)` and to the real root
  -- `D.root i ⟨φ u, _⟩` for `u` near `a`.
  let r₀ : Fin p.natDegree → (Fin d → ℝ) → ℂ := fun j u ↦
    if e_exp j = 0 then w j (fun s ↦ (u s : ℂ), 0) else 0
  have hH_zero_eval : ∀ (j : Fin p.natDegree), 0 ≤ e_exp j → ∀ u ∈ ball a ρ,
      H_tilde j (fun s ↦ (u s : ℂ), 0) =
        (g.map (MvPolynomial.eval (φ u))).eval₂ Complex.ofRealHom (r₀ j u) := by
    intro j hj u hu
    have hΦu : Φ (fun s ↦ (u s : ℂ)) = fun l ↦ (φ u l : ℂ) := hreal u hu
    have hψ0 : ∀ q0 : MvPolynomial (Fin n) ℝ,
        ψ (fun s ↦ (u s : ℂ), 0) q0 = (MvPolynomial.eval (φ u) q0 : ℂ) := by
      intro q0
      simp only [ψ, MvPolynomial.coe_eval₂Hom, hΦu]
      have hzero_pow : ∀ l : Fin n, (0 : ℂ) ^ (mFact * c l) = 0 := fun l ↦ by
        have hcl : 0 < c l := hc.pos l
        exact zero_pow (Nat.mul_ne_zero hmFact_pos.ne' hcl.ne')
      simp only [hzero_pow, add_zero]
      have hhom := MvPolynomial.hom_eval₂ q0 (RingHom.id ℝ) Complex.ofRealHom (φ u)
      rw [RingHom.comp_id] at hhom
      exact hhom.symm
    have hNj : N j = 0 := by
      dsimp only [N]
      have : (-e_exp j).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      simp [this]
    dsimp only [H_tilde]
    rw [Polynomial.eval₂_eq_sum_range' (f := Complex.ofRealHom) (x := r₀ j u) (n := kDeg + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Polynomial.coeff_map, hψ0, Complex.ofRealHom_eq_coe, r₀]
    by_cases he0 : e_exp j = 0
    · simp [hNj, he0]
    · have hepos : 0 < e_exp j := lt_of_le_of_ne hj (Ne.symm he0)
      rcases l with _ | l
      · simp [hNj, he0]
      · have hpos : 0 < (N j + (l + 1 : ℕ) * e_exp j).toNat := by
          rw [hNj]
          have : 0 < ((l + 1 : ℕ) : ℤ) * e_exp j := by positivity
          omega
        simp only [he0, ↓reduceIte]
        rw [zero_pow hpos.ne', mul_zero, zero_mul, zero_pow (Nat.succ_ne_zero l), mul_zero]
  -- By `MvPolynomial.roots_lazardEval_eq_map_of_laurent`, the complex roots of `p(φ u, ·)` near
  -- `a` are precisely `{r₀ j u | 0 ≤ e_exp j}`.
  have hreal_roots : ∀ᶠ u in 𝓝 a,
      ((q.lazardEval (Polynomial.C ∘ φ u)).map Complex.ofRealHom).roots =
        (Finset.univ.filter (fun j ↦ 0 ≤ e_exp j)).val.map (fun j ↦ r₀ j u) := by
    filter_upwards [ball_mem_nhds a hρ] with u hu
    let z : Fin d → ℂ := fun s ↦ (u s : ℂ)
    have hz : z ∈ ball z₀ ρ := by
      have hdist : dist z z₀ = dist u a := by
        simpa only [z, z₀, Function.comp_def] using
          (Complex.isometry_ofReal.postcomp_pi).dist_eq u a
      exact hdist.trans_lt hu
    have hΦu : Φ z = fun l ↦ (φ u l : ℂ) := hreal u hu
    let fC := Polynomial.mapRingHom Complex.ofRealHom
    let qC := MvPolynomial.map fC q
    have hfC : Injective fC := Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    have hexpC : qC.lazardExponent (Polynomial.C ∘ (fun l ↦ (φ u l : ℂ))) =
        q.lazardExponent (Polynomial.C ∘ φ u) := by
      simpa only [qC, Function.comp_def, fC, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Complex.ofRealHom_eq_coe] using
        MvPolynomial.lazardExponent_map fC hfC q (Polynomial.C ∘ φ u)
    have hevalC : qC.lazardEval (Polynomial.C ∘ (fun l ↦ (φ u l : ℂ))) =
        (q.lazardEval (Polynomial.C ∘ φ u)).map Complex.ofRealHom := by
      simpa only [qC, Function.comp_def, fC, Polynomial.coe_mapRingHom, Polynomial.map_C,
        Complex.ofRealHom_eq_coe] using
        MvPolynomial.lazardEval_map fC hfC q (Polynomial.C ∘ φ u)
    have hcx : TauCeti.IsLazardEvaluator {qC.lazardExponent (Polynomial.C ∘ (fun l ↦ (φ u l : ℂ)))}
        (mFact • c) :=
      (hc.mono (by
        rw [hexpC, Set.singleton_subset_iff]
        exact Set.mem_union_right _ (Set.mem_range_self _))).smul hmFact_pos
    have hpow0 : (0 : ℂ) ^ mFact = 0 := zero_pow hmFact_pos.ne'
    have hsub0 : (z, (0 : ℂ)) ∈ ball z₀ ρ ×ˢ ball (0 : ℂ) ρ := ⟨hz, mem_ball_self hρ⟩
    have hU : AnalyticAt ℂ (fun y : ℂ ↦ u4 0 (z, y ^ mFact)) 0 :=
      (hu4 0 (z, 0) hsub0).comp_of_eq (analyticAt_const.prod (analyticAt_id.pow mFact))
        (by simp [hpow0])
    have hU0 : u4 0 (z, (0 : ℂ) ^ mFact) ≠ 0 := by
      rw [hpow0]; exact (hforms4 (z, 0) hsub0 0).1
    have hw' : ∀ j, AnalyticAt ℂ (fun y ↦ w j (z, y)) 0 := fun j ↦
      (hw j (z, 0) ⟨hz, mem_ball_self hR⟩).comp (analyticAt_const.prod analyticAt_id)
    have hw0' : ∀ j, e_exp j < 0 → w j (z, 0) ≠ 0 := fun j _ ↦
      hw0 j (z, 0) ⟨hz, mem_ball_self hR⟩
    have hsplit : ∀ᶠ y in 𝓝[≠] (0 : ℂ),
        (MvPolynomial.aeval (MvPolynomial.monomialCurve
            (Polynomial.C ∘ (fun l ↦ (φ u l : ℂ))) (mFact • c)) qC).eval (Polynomial.C y) =
          Polynomial.C (y ^ (mFact * Finsupp.weight c vLead : ℤ) * u4 0 (z, y ^ mFact)) *
            ∏ j, (Polynomial.X - Polynomial.C (y ^ e_exp j * w j (z, y))) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hR), self_mem_nhdsWithin]
        with y hy hy0
      have hy0' : y ≠ 0 := hy0
      have hsub' := hsubmem (z, y) ⟨hz, hy⟩
      have hlead' := (hforms4 (z, y ^ mFact) hsub' 0).2
      simp only [P4, v4, Matrix.cons_val_zero, ← MvPolynomial.eval₂_eq_eval_map,
        ← pow_mul] at hlead'
      have hfac' := (hfac (z, y) ⟨hz, hy, hy0'⟩).2
      simp only [F_def, Polynomial.coeff_map, Polynomial.coeff_natDegree,
        MvPolynomial.coe_eval₂Hom, ← pow_mul] at hfac'
      rw [hΦu] at hfac' hlead'
      rw [MvPolynomial.aeval_monomialCurve_map_optionEquivRight_eval Complex.ofRealHom]
      dsimp only [mFact] at hlead' ⊢
      simpa only [Function.comp_def, ← pow_mul, hlead', ← Int.natCast_mul, zpow_natCast,
        hform (z, y) ⟨hz, hy, hy0'⟩] using hfac'
    rw [← hevalC]
    exact MvPolynomial.roots_lazardEval_eq_map_of_laurent qC _ _ hcx hU hU0 hw' hw0' hsplit
  -- Step 6: Pull back from chart coordinates `u ∈ 𝓝 a` to `x ∈ 𝓝 x₀` in `S`.
  have hr₀_cont : ∀ j : Fin p.natDegree, ContinuousAt (r₀ j) a := by
    intro j
    dsimp only [r₀]
    split_ifs
    · have hpair : ContinuousAt (fun u : Fin d → ℝ ↦ ((fun s ↦ (u s : ℂ)), (0 : ℂ))) a :=
        (continuous_pi fun s ↦ Complex.continuous_ofReal.comp
          (continuous_apply s)).continuousAt.prodMk continuousAt_const
      exact (hw j (z₀, 0) ⟨mem_ball_self hρ, mem_ball_self hR⟩).continuousAt.comp_of_eq hpair rfl
    · exact continuousAt_const
  have hofReal_tendsto : Tendsto (fun u : Fin d → ℝ ↦ (fun s ↦ (u s : ℂ))) (𝓝 a) (𝓝 z₀) :=
    (continuous_pi fun s ↦ Complex.continuous_ofReal.comp (continuous_apply s)).tendsto a
  have hH_const_zero : ∀ᶠ u in 𝓝 a, ∀ j : Fin p.natDegree,
      H_tilde j (fun s ↦ (u s : ℂ), 0) = 0 ↔ H_tilde j (z₀, 0) = 0 := by
    filter_upwards [ball_mem_nhds a hρ, hofReal_tendsto.eventually hev_ord_eq] with u hu hord j
    have hz : (fun s ↦ (u s : ℂ)) ∈ ball z₀ ρ := by
      have hdist : dist (fun s ↦ (u s : ℂ)) z₀ = dist u a := by
        simpa only [z₀, Function.comp_def] using (Complex.isometry_ofReal.postcomp_pi).dist_eq u a
      exact hdist.trans_lt hu
    have hAn_u : AnalyticAt ℂ (fun y ↦ H_tilde j (fun s ↦ (u s : ℂ), y)) 0 :=
      (hH_analytic j (_, 0) ⟨hz, mem_ball_self hR⟩).comp (analyticAt_const.prod analyticAt_id)
    have hAn_z₀ : AnalyticAt ℂ (fun y ↦ H_tilde j (z₀, y)) 0 :=
      (hH_analytic j (z₀, 0) ⟨mem_ball_self hρ, mem_ball_self hR⟩).comp
        (analyticAt_const.prod analyticAt_id)
    rw [← hAn_u.analyticOrderAt_ne_zero, ← hAn_z₀.analyticOrderAt_ne_zero, hord j, hd_eq j]
  let ψ_S : S → Fin d → ℝ := fun x ↦ TauCeti.firstCoords ℝ n d (ch x.1)
  have hψ_cont : ContinuousAt ψ_S x₀ :=
    (TauCeti.firstCoords ℝ n d).continuous.continuousAt.comp
      ((ch.continuousOn.continuousAt (ch.open_source.mem_nhds hx₀ch)).comp
        continuous_subtype_val.continuousAt)
  have hφψ_ev : ∀ᶠ x in 𝓝 x₀, φ (ψ_S x) = x.1 := by
    have hsrc : ∀ᶠ x : S in 𝓝 x₀, x.1 ∈ ch.source :=
      continuous_subtype_val.continuousAt.eventually (ch.open_source.mem_nhds hx₀ch)
    exact hsrc.mono fun x hx ↦ hch.symm_firstCoords_firstCoords_apply hx x.2
  have hroot_cont : ContinuousAt (fun x : S ↦ (D.root i x : ℂ)) x₀ :=
    Complex.continuous_ofReal.continuousAt.comp (D.continuous_root i).continuousAt
  have hsep : ∀ᶠ x in 𝓝 x₀, ∀ j : Fin p.natDegree,
      r₀ j a ≠ (D.root i x₀ : ℂ) → r₀ j (ψ_S x) ≠ (D.root i x : ℂ) := by
    refine eventually_all.mpr fun j ↦ ?_
    by_cases hneq : r₀ j a = (D.root i x₀ : ℂ)
    · exact Eventually.of_forall fun _ h ↦ (h hneq).elim
    · have hc1 : ContinuousAt (fun x : S ↦ r₀ j (ψ_S x)) x₀ :=
        (hr₀_cont j).comp_of_eq hψ_cont rfl
      have hdiff : ContinuousAt (fun x : S ↦ r₀ j (ψ_S x) - (D.root i x : ℂ)) x₀ :=
        hc1.sub hroot_cont
      exact (hdiff.eventually_ne (sub_ne_zero.mpr hneq)).mono fun _ hx _ ↦ sub_ne_zero.mp hx
  filter_upwards [hφψ_ev, hψ_cont.eventually (ball_mem_nhds a hρ),
    hψ_cont.eventually hreal_roots, hψ_cont.eventually hH_const_zero, hsep]
    with x hφψ hball hroots hHconst hsep_x
  have hpos_i : 0 < D.multiplicity () i := by
    obtain ⟨⟨⟩, h⟩ := D.exists_multiplicity_pos i
    exact h
  have hF_ne : (lastVarEquiv n).symm p ≠ 0 :=
    (map_ne_zero_iff _ (lastVarEquiv n).symm.injective).mpr hp
  have hq_eq : MvPolynomial.optionEquivRight ℝ (Fin n)
      (MvPolynomial.rename finSuccEquivLast ((lastVarEquiv n).symm p)) = q := by
    rw [lastVarEquiv_symm_eq, MvPolynomial.rename_rename, Equiv.self_comp_symm,
      MvPolynomial.rename_id_apply]
  have hisRoot : (q.lazardEval (Polynomial.C ∘ x.1)).IsRoot (D.root i x) := by
    have h := (D.multiplicity_pos_iff x).mp hpos_i
    simpa [hq_eq] using h.2
  have hq_ne : q.lazardEval (Polynomial.C ∘ x.1) ≠ 0 := by
    rw [← hq_eq]
    exact (MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_zero_iff x.1).not.mpr
      hF_ne
  have hmem_roots : (D.root i x : ℂ) ∈
      ((q.lazardEval (Polynomial.C ∘ φ (ψ_S x))).map Complex.ofRealHom).roots := by
    rw [hφψ, Polynomial.mem_roots (Polynomial.map_ne_zero hq_ne), Polynomial.IsRoot.def,
      Polynomial.eval_map]
    change Polynomial.eval₂ Complex.ofRealHom (Complex.ofRealHom (D.root i x))
      (q.lazardEval (Polynomial.C ∘ x.1)) = 0
    rw [Polynomial.eval₂_at_apply, Polynomial.IsRoot.def.mp hisRoot, map_zero]
  rw [hroots, Multiset.mem_map] at hmem_roots
  obtain ⟨j, hj_mem, hj_eq⟩ := hmem_roots
  have hj_nonneg : 0 ≤ e_exp j := (Finset.mem_filter.mp (Finset.mem_def.mpr hj_mem)).2
  have hj_a : r₀ j a = (D.root i x₀ : ℂ) := by
    by_contra hne
    exact hsep_x j hne hj_eq
  have hev_x : (evalSec x : ℂ) = H_tilde j (fun s ↦ (ψ_S x s : ℂ), 0) := by
    rw [hH_zero_eval j hj_nonneg (ψ_S x) hball, hφψ, hj_eq]
    dsimp only [evalSec, G]
    rw [← eval_map_lastVarEquiv, AlgEquiv.apply_symm_apply]
    change Complex.ofRealHom _ = Polynomial.eval₂ Complex.ofRealHom
      (Complex.ofRealHom (D.root i x)) _
    rw [Polynomial.eval₂_at_apply]
  have hev_x₀ : (evalSec x₀ : ℂ) = H_tilde j (z₀, 0) := by
    have h0 := hH_zero_eval j hj_nonneg a (mem_ball_self hρ)
    rw [hφa, hj_a] at h0
    rw [h0]
    dsimp only [evalSec, G]
    rw [← eval_map_lastVarEquiv, AlgEquiv.apply_symm_apply]
    change Complex.ofRealHom _ = Polynomial.eval₂ Complex.ofRealHom
      (Complex.ofRealHom (D.root i x₀)) _
    rw [Polynomial.eval₂_at_apply]
  rw [← Complex.ofReal_eq_zero, ← Complex.ofReal_eq_zero, hev_x, hev_x₀]
  exact hHconst j

/-- **Analytic resultant lifting lemma (general irreducible `p`, including `p.coeff 0 = 0` and
`p ∣ g`)**:
Let `p, g ∈ (ℝ[X₀, …, X_{n-1}])[Y]` with `p` irreducible, primitive, and `p.discr ≠ 0`. Over a
connected analytic submanifold `S ⊆ ℝⁿ` where `p.leadingCoeff`, `p.trailingCoeff`, `p.discr`,
and `p.resultant g` have constant Lazard valuations and `p` does not nullify on `S`, `g` is
`SignInvariant` on every section of `p`'s `LazardDelineation` over `S`. -/
theorem signInvariant_on_sectionSet_of_irreducible_resultant_lazardValuation_eq
    {n d : ℕ} {S : Set (Fin n → ℝ)}
    (p g : Polynomial (MvPolynomial (Fin n) ℝ))
    (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (hp_irr : Irreducible p) (hp_discr : p.discr ≠ 0) (hp_prim : p.IsPrimitive)
    (hlead_eq : ∀ x ∈ S, ∀ y ∈ S,
      p.leadingCoeff.lazardValuation x = p.leadingCoeff.lazardValuation y)
    (htrail_eq : ∀ x ∈ S, ∀ y ∈ S,
      p.trailingCoeff.lazardValuation x = p.trailingCoeff.lazardValuation y)
    (hdiscr_eq : ∀ x ∈ S, ∀ y ∈ S,
      p.discr.lazardValuation x = p.discr.lazardValuation y)
    (hres_eq : ∀ x ∈ S, ∀ y ∈ S,
      (p.resultant g).lazardValuation x = (p.resultant g).lazardValuation y)
    (hnonnull : ∀ x ∈ S, p.map (MvPolynomial.eval x) ≠ 0)
    (D : TauCeti.LazardDelineation (fun _ : Unit ↦ (lastVarEquiv n).symm p) S)
    (i : Fin D.count) :
    TauCeti.SignInvariant
      (fun z : S × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) ((lastVarEquiv n).symm g))
      (TauCeti.sectionSet D.root i) := by
  classical
  by_cases hres0 : p.resultant g = 0
  · -- Case 1: `p.resultant g = 0` ⇒ `p ∣ g`, so `g = 0` identically on every section of `p`.
    let K := FractionRing (MvPolynomial (Fin n) ℝ)
    let ιK := algebraMap (MvPolynomial (Fin n) ℝ) K
    have hinj : Injective ιK := IsFractionRing.injective _ _
    have hmap_res : (p.map ιK).resultant (g.map ιK) = 0 := by
      have hdeg_p : (p.map ιK).natDegree = p.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hinj _
      have hdeg_g : (g.map ιK).natDegree = g.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hinj _
      change (p.map ιK).resultant (g.map ιK) (p.map ιK).natDegree (g.map ιK).natDegree = 0
      rw [hdeg_p, hdeg_g, Polynomial.resultant_map_map, hres0, map_zero]
    have hnotcop : ¬ IsCoprime (p.map ιK) (g.map ιK) :=
      ((Polynomial.resultant_eq_zero_iff).mp hmap_res).2
    have hpK_irr : Irreducible (p.map ιK) :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hp_prim).mp hp_irr
    have hdvdK : p.map ιK ∣ g.map ιK := by
      by_contra hndvd
      exact hnotcop (hpK_irr.coprime_iff_not_dvd.mpr hndvd)
    have hdvd : p ∣ g := (hp_prim.dvd_iff_fraction_map_dvd_fraction_map (K := K)).mpr hdvdK
    obtain ⟨q, rfl⟩ := hdvd
    have hzero_sec : ∀ z ∈ TauCeti.sectionSet D.root i,
        MvPolynomial.eval (Fin.snoc z.1.1 z.2) ((lastVarEquiv n).symm (p * q)) = 0 := by
      intro z hz
      rw [TauCeti.mem_sectionSet] at hz
      have hpos : 0 < D.multiplicity () i := by
        obtain ⟨⟨⟩, h⟩ := D.exists_multiplicity_pos i
        exact h
      have hisRoot := ((D.multiplicity_pos_iff z.1).mp hpos).2
      have hmap_eq : (MvPolynomial.optionEquivRight ℝ (Fin n)
          (MvPolynomial.rename finSuccEquivLast ((lastVarEquiv n).symm p))).lazardEval
            (Polynomial.C ∘ z.1.1) = p.map (MvPolynomial.eval z.1.1) := by
        have h1 := MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map
          (f := (lastVarEquiv n).symm p) (α := z.1.1)
        have h2 : MvPolynomial.optionEquivLeft ℝ (Fin n)
            (MvPolynomial.rename finSuccEquivLast ((lastVarEquiv n).symm p)) = p := by
          rw [← lastVarEquiv_eq, AlgEquiv.apply_symm_apply]
        rw [h2] at h1
        exact h1 (hnonnull z.1.1 z.1.2)
      rw [hmap_eq, Polynomial.IsRoot.def] at hisRoot
      rw [← eval_map_lastVarEquiv, AlgEquiv.apply_symm_apply, Polynomial.map_mul,
        Polynomial.eval_mul, ← hz, hisRoot, zero_mul]
    exact (TauCeti.signInvariant_const 0).congr fun z hz ↦ (hzero_sec z hz).symm
  -- Case 2: `p.resultant g ≠ 0` and `p.coeff 0 ≠ 0`.
  by_cases h0 : p.coeff 0 = 0
  swap
  · rw [Polynomial.trailingCoeff_eq_coeff_zero h0] at htrail_eq
    exact signInvariant_on_sectionSet_of_resultant_lazardValuation_eq_of_coeff_zero_ne_zero
      p g hS hconn hp_irr.ne_zero h0 hp_discr hres0
      hlead_eq htrail_eq hdiscr_eq hres_eq D i
  -- Case 3: `p.coeff 0 = 0` ⇒ `p = X * C c` with `c` a unit, so the sole root is `0`.
  · obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr h0
    have hq_unit : IsUnit q := by
      rcases hp_irr.isUnit_or_isUnit rfl with hX | hq
      · exact (Polynomial.not_isUnit_X hX).elim
      · exact hq
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hq_unit
    have hroot_zero : ∀ x : S, D.root i x = 0 := by
      intro x
      have hpos : 0 < D.multiplicity () i := by
        obtain ⟨⟨⟩, h⟩ := D.exists_multiplicity_pos i
        exact h
      have hisRoot := ((D.multiplicity_pos_iff x).mp hpos).2
      have hmap_eq : (MvPolynomial.optionEquivRight ℝ (Fin n)
          (MvPolynomial.rename finSuccEquivLast
            ((lastVarEquiv n).symm (Polynomial.X * Polynomial.C c)))).lazardEval
            (Polynomial.C ∘ x.1) = (Polynomial.X * Polynomial.C c).map (MvPolynomial.eval x.1) := by
        have h1 := MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map
          (f := (lastVarEquiv n).symm (Polynomial.X * Polynomial.C c)) (α := x.1)
        have h2 : MvPolynomial.optionEquivLeft ℝ (Fin n)
            (MvPolynomial.rename finSuccEquivLast
              ((lastVarEquiv n).symm (Polynomial.X * Polynomial.C c))) =
            Polynomial.X * Polynomial.C c := by
          rw [← lastVarEquiv_eq, AlgEquiv.apply_symm_apply]
        rw [h2] at h1
        exact h1 (hnonnull x.1 x.2)
      rw [hmap_eq, Polynomial.IsRoot.def, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hisRoot
      obtain ⟨r, hr, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hc
      simp only [MvPolynomial.eval_C] at hisRoot
      exact (mul_eq_zero.mp hisRoot).resolve_right hr.ne_zero
    have hres_formula : (Polynomial.X * Polynomial.C c).resultant g =
        c ^ g.natDegree * g.coeff 0 := by
      have hXc : Polynomial.X * Polynomial.C c =
          Polynomial.C c * (Polynomial.X - Polynomial.C 0) := by
        rw [map_zero, sub_zero, mul_comm]
      have hdeg1 : (Polynomial.X * Polynomial.C c).natDegree = 1 := by
        rw [mul_comm, Polynomial.natDegree_C_mul hc.ne_zero, Polynomial.natDegree_X]
      change (Polynomial.X * Polynomial.C c).resultant g
        (Polynomial.X * Polynomial.C c).natDegree g.natDegree = _
      rw [hdeg1, hXc, Polynomial.resultant_C_mul_left,
        Polynomial.resultant_X_sub_C_left (g := g) (n := g.natDegree) 0 le_rfl,
        Polynomial.coeff_zero_eq_eval_zero]
    have hdvd_g0 : g.coeff 0 ∣ (Polynomial.X * Polynomial.C c).resultant g :=
      ⟨c ^ g.natDegree, by rw [hres_formula, mul_comm]⟩
    have hg0_val : ∀ x ∈ S, ∀ y ∈ S,
        (g.coeff 0).lazardValuation x = (g.coeff 0).lazardValuation y :=
      fun x hx y hy ↦
        MvPolynomial.lazardValuation_eq_of_dvd (g.coeff 0) hres0 hdvd_g0 hconn continuousOn_id
          hres_eq hx hy
    have hg0_si :
        TauCeti.SignInvariant (fun x : Fin n → ℝ ↦ MvPolynomial.eval x (g.coeff 0)) S := by
      have hre : ∀ x ∈ S, ∀ y ∈ S,
          MvPolynomial.lazardValuationReindex (g.coeff 0) (Equiv.refl (Fin n)) x =
            MvPolynomial.lazardValuationReindex (g.coeff 0) (Equiv.refl (Fin n)) y := by
        simpa using hg0_val
      exact hconn.signInvariant_eval_of_lazardValuationReindex_eq hre
    have heq_on : Set.EqOn
        (fun z : S × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) ((lastVarEquiv n).symm g))
        (fun z : S × ℝ ↦ MvPolynomial.eval z.1.1 (g.coeff 0))
        (TauCeti.sectionSet D.root i) := by
      intro z hz
      rw [TauCeti.mem_sectionSet] at hz
      dsimp only
      rw [← eval_map_lastVarEquiv, AlgEquiv.apply_symm_apply, ← hz, hroot_zero z.1,
        ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    exact (hg0_si.comp (u := fun z : S × ℝ ↦ z.1.1) (fun z _ ↦ z.1.2)).congr heq_on.symm

/-- **Full equational-constraint Lazard lifting on sections (`thm:point-curtains` engine)**:
Given `f : MvPolynomial (Fin (n + 1)) ℝ`, an irreducible basis `E` of `{lastVarEquiv n f}`,
a finite problem family `A`, and a connected analytic submanifold `S ⊆ ℝⁿ` on which `f` does
not nullify and every polynomial in
`ecLazardProjection (lastVarEquiv n f) E (A.image (lastVarEquiv n))` has constant Lazard
valuation:
1. `{f}` admits a `LazardDelineation` `D` over `S`;
2. `f = 0` on every section of `D` and `f ≠ 0` on every sector of `D`;
3. every `g ∈ A` is `SignInvariant` on every section of `D`. -/
theorem exists_lazardDelineation_ec_signInvariant {n d : ℕ}
    {S : Set (Fin n → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold d S) (hconn : IsPreconnected S)
    (f : MvPolynomial (Fin (n + 1)) ℝ) (A : Finset (MvPolynomial (Fin (n + 1)) ℝ))
    {E : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}
    (hE : ({lastVarEquiv n f} : Finset _).IsIrreducibleBasis E)
    (hproj : ∀ q ∈ ecLazardProjection (lastVarEquiv n f) E (A.image (lastVarEquiv n)),
      ∀ x ∈ S, ∀ y ∈ S, q.lazardValuation x = q.lazardValuation y)
    (hnonnull : ∀ x ∈ S, (lastVarEquiv n f).map (MvPolynomial.eval x) ≠ 0) :
    ∃ D : TauCeti.LazardDelineation (fun _ : Unit ↦ f) S,
      (∀ i : Fin D.count, ∀ z ∈ TauCeti.sectionSet D.root i,
        MvPolynomial.eval (Fin.snoc z.1.1 z.2) f = 0) ∧
      (∀ j : Fin (D.count + 1), ∀ z ∈ TauCeti.sectorSet D.root j,
        MvPolynomial.eval (Fin.snoc z.1.1 z.2) f ≠ 0) ∧
      (∀ g ∈ A, ∀ i : Fin D.count,
        TauCeti.SignInvariant (fun z : S × ℝ ↦ MvPolynomial.eval (Fin.snoc z.1.1 z.2) g)
          (TauCeti.sectionSet D.root i)) := by
  classical
  let _ : NormalizedGCDMonoid (MvPolynomial (Fin n) ℝ) := mvPolyNormalizedGCDMonoid n
  have hPL : ∀ q ∈ ({lastVarEquiv n f} : Finset _).lazardProjection E,
      ∀ x ∈ S, ∀ y ∈ S, q.lazardValuation x = q.lazardValuation y := fun q hq ↦
    hproj q (lazardProjection_subset_ecLazardProjection _ E _ (mem_lazardProjectionMv.mpr hq))
  obtain ⟨D_E⟩ := TauCeti.nonempty_lazardDelineation_basis_of_lazardProjection hE hS hconn hPL
  let D_fam := D_E.ofIrreducibleBasis hE fun _ hf' ↦
    hPL _ (Finset.content_mem_lazardProjection hf')
  let D : TauCeti.LazardDelineation (fun _ : Unit ↦ f) S :=
    { nonempty := D_fam.nonempty
      count := D_fam.count
      root := D_fam.root
      continuous_root := D_fam.continuous_root
      strictMono_root := D_fam.strictMono_root
      exponent := fun _ ↦ D_fam.exponent ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩
      lazardExponent_eq := fun _ x ↦ by
        have h := D_fam.lazardExponent_eq ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩ x
        simpa [← lastVarEquiv_symm_eq] using h
      multiplicity := fun _ i ↦ D_fam.multiplicity ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩ i
      rootMultiplicity_root := fun _ i x ↦ by
        have h := D_fam.rootMultiplicity_root ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩ i x
        simpa [← lastVarEquiv_symm_eq] using h
      exists_root_eq := fun _ x _ z hz ↦
        D_fam.exists_root_eq ⟨lastVarEquiv n f, Finset.mem_singleton_self _⟩ x
          (by simpa [← lastVarEquiv_symm_eq] using
            (show f ≠ 0 from fun hf0 ↦ hnonnull x.1 x.2 (by simp [hf0])))
          z (by simpa [← lastVarEquiv_symm_eq] using hz)
      exists_multiplicity_pos := fun i ↦ by
        obtain ⟨⟨p, hp⟩, hpos⟩ := D_fam.exists_multiplicity_pos i
        have hp' : p = lastVarEquiv n f := Finset.mem_singleton.mp hp
        subst hp'
        exact ⟨(), hpos⟩ }
  have hmap_f : ∀ x : S,
      (MvPolynomial.optionEquivRight ℝ (Fin n)
        (MvPolynomial.rename finSuccEquivLast f)).lazardEval (Polynomial.C ∘ x.1) =
      (lastVarEquiv n f).map (MvPolynomial.eval x.1) := fun x ↦ by
    rw [lastVarEquiv_eq]
    exact MvPolynomial.lazardEval_optionEquivRight_rename_finSuccEquivLast_eq_map
      (by simpa [← lastVarEquiv_eq] using hnonnull x.1 x.2)
  refine ⟨D, ?_, ?_, ?_⟩
  · intro i z hz
    rw [TauCeti.mem_sectionSet] at hz
    have hpos : 0 < D.multiplicity () i := by
      obtain ⟨⟨⟩, h⟩ := D.exists_multiplicity_pos i
      exact h
    have hisRoot := ((D.multiplicity_pos_iff z.1).mp hpos).2
    rw [hmap_f z.1, Polynomial.IsRoot.def, eval_map_lastVarEquiv, hz] at hisRoot
    exact hisRoot
  · intro j z hz hzero
    have hrm := D.rootMultiplicity_eq_zero_of_mem_sectorSet () hz
    rw [hmap_f z.1] at hrm
    have hisRoot : ((lastVarEquiv n f).map (MvPolynomial.eval z.1.1)).IsRoot z.2 := by
      rw [Polynomial.IsRoot.def, eval_map_lastVarEquiv]
      exact hzero
    have hpos := (Polynomial.rootMultiplicity_pos (hnonnull z.1.1 z.1.2)).mpr hisRoot
    omega
  · intro g hg i
    let i_E : Fin D_E.count := Fin.cast (D_E.ofIrreducibleBasis_count hE _) i
    have hroot_eq : ∀ x : S, D.root i x = D_E.root i_E x := fun x ↦
      D_E.ofIrreducibleBasis_root hE _ i x
    obtain ⟨⟨e, heE⟩, hmult_e⟩ := D_E.exists_multiplicity_pos i_E
    have he_dvd_f : e ∣ lastVarEquiv n f := by
      obtain ⟨p, hp, -, hdvd⟩ := (hE.exists_associated_iff (hE.irreducible e heE)
        (hE.natDegree_pos e heE)).mp ⟨e, heE, Associated.refl e⟩
      exact (Finset.mem_singleton.mp hp) ▸ hdvd
    have he_nonnull : ∀ x ∈ S, e.map (MvPolynomial.eval x) ≠ 0 := by
      intro x hx h0
      obtain ⟨cof, hcof⟩ := he_dvd_f
      apply hnonnull x hx
      rw [hcof, Polynomial.map_mul, h0, zero_mul]
    have hle_eq : ∀ x ∈ S, ∀ y ∈ S,
        e.leadingCoeff.lazardValuation x = e.leadingCoeff.lazardValuation y :=
      hPL _ (Finset.leadingCoeff_mem_lazardProjection heE)
    have htr_eq : ∀ x ∈ S, ∀ y ∈ S,
        e.trailingCoeff.lazardValuation x = e.trailingCoeff.lazardValuation y :=
      hPL _ (Finset.trailingCoeff_mem_lazardProjection heE)
    have hdi_eq : ∀ x ∈ S, ∀ y ∈ S,
        e.discr.lazardValuation x = e.discr.lazardValuation y :=
      hPL _ (Finset.discr_mem_lazardProjection heE)
    have hres_eq : ∀ x ∈ S, ∀ y ∈ S,
        (e.resultant (lastVarEquiv n g)).lazardValuation x =
          (e.resultant (lastVarEquiv n g)).lazardValuation y :=
      hproj _ (resultant_mem_ecLazardProjection heE (Finset.mem_image_of_mem _ hg))
    have he_discr : e.discr ≠ 0 := hE.isSquarefreeBasis.discr_ne_zero heE
    obtain ⟨D_e'⟩ := e.nonempty_lazardDelineation_of_lazardValuation_eq hS hconn
      (hE.irreducible e heE).ne_zero he_discr hle_eq htr_eq hdi_eq
    have hsymm_eq : (fun _ : Unit ↦ MvPolynomial.rename finSuccEquivLast.symm
        ((MvPolynomial.optionEquivLeft ℝ (Fin n)).symm e)) =
        (fun _ : Unit ↦ (lastVarEquiv n).symm e) := by
      funext _; exact (lastVarEquiv_symm_eq e).symm
    let D_e : TauCeti.LazardDelineation (fun _ : Unit ↦ (lastVarEquiv n).symm e) S :=
      hsymm_eq ▸ D_e'
    have hroot_mem_De : ∀ x : S, ∃ j : Fin D_e.count, D_e.root j x = D_E.root i_E x := by
      intro x
      have hisRoot := ((D_E.multiplicity_pos_iff x).mp hmult_e).2
      have he_ne : (lastVarEquiv n).symm e ≠ 0 :=
        (map_ne_zero_iff _ (lastVarEquiv n).symm.injective).mpr (hE.irreducible e heE).ne_zero
      have hroot_De : ((MvPolynomial.optionEquivRight ℝ (Fin n)
          (MvPolynomial.rename finSuccEquivLast ((lastVarEquiv n).symm e))).lazardEval
            (Polynomial.C ∘ x.1)).IsRoot (D_E.root i_E x) := by
        simpa [lastVarEquiv_symm_eq] using hisRoot
      obtain ⟨j, hj, _⟩ := (D_e.isRoot_iff (k := ()) he_ne x (D_E.root i_E x)).mp hroot_De
      exact ⟨j, hj⟩
    obtain ⟨x₀, hx₀⟩ := hS.nonempty
    obtain ⟨j₀, hj₀_x₀⟩ := hroot_mem_De ⟨x₀, hx₀⟩
    have hj₀_all : ∀ x : S, D_e.root j₀ x = D_E.root i_E x := by
      have : PreconnectedSpace S := Subtype.preconnectedSpace hconn
      have hclopen : IsClopen {x : S | D_e.root j₀ x = D_E.root i_E x} := by
        have hclosed : IsClosed {x : S | D_e.root j₀ x = D_E.root i_E x} :=
          isClosed_eq (D_e.continuous_root j₀) (D_E.continuous_root i_E)
        have hopen : IsOpen {x : S | D_e.root j₀ x = D_E.root i_E x} := by
          have hcompl : {x : S | D_e.root j₀ x = D_E.root i_E x}ᶜ =
              ⋃ j ∈ (Finset.univ.erase j₀), {x : S | D_e.root j x = D_E.root i_E x} := by
            ext x
            simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase,
              Finset.mem_univ, and_true]
            constructor
            · intro hne
              obtain ⟨j, hj⟩ := hroot_mem_De x
              refine ⟨j, ?_, hj⟩
              rintro rfl
              exact hne hj
            · rintro ⟨j, hne, hj⟩ h0
              exact hne ((D_e.strictMono_root x).injective (hj.trans h0.symm))
          rw [← isClosed_compl_iff, hcompl]
          exact (Finset.finite_toSet _).isClosed_biUnion fun j _ ↦
            isClosed_eq (D_e.continuous_root j) (D_E.continuous_root i_E)
        exact ⟨hclosed, hopen⟩
      have huniv : {x : S | D_e.root j₀ x = D_E.root i_E x} = Set.univ := by
        rcases isClopen_iff.mp hclopen with hempty | huniv
        · exfalso
          have : (⟨x₀, hx₀⟩ : S) ∈ (∅ : Set S) := hempty ▸ hj₀_x₀
          exact this
        · exact huniv
      intro x
      have hx : x ∈ {y : S | D_e.root j₀ y = D_E.root i_E y} := by
        rw [huniv]
        trivial
      exact hx
    have hsec_eq : TauCeti.sectionSet D.root i = TauCeti.sectionSet D_e.root j₀ := by
      ext z
      simp only [TauCeti.mem_sectionSet, hroot_eq z.1, ← hj₀_all z.1]
    rw [hsec_eq]
    have hg_symm : (lastVarEquiv n).symm (lastVarEquiv n g) = g := AlgEquiv.symm_apply_apply _ g
    simpa only [hg_symm] using
      signInvariant_on_sectionSet_of_irreducible_resultant_lazardValuation_eq
        e (lastVarEquiv n g) hS hconn (hE.irreducible e heE) he_discr
        (hE.isPrimitive heE) hle_eq htr_eq hdi_eq hres_eq he_nonnull D_e j₀

end Papers.arxiv_2302_06814
