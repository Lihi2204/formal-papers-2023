module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Jesse Goodman, Mohit
   Gurumukhani, "Extractors for Polynomial Sources over $\mathbb{F}_2$", arXiv:2309.11019,
   https://arxiv.org/abs/2309.11019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Affine
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Probability.BitString.LinearHash
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Extractor.Basic
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Probability.Extractor.LeftoverHash
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Preliminaries for Extractors for Polynomial Sources over `𝔽₂`

This module defines the core mathematical objects of arXiv:2309.11019 (Eshan Chattopadhyay,
Jesse Goodman, Mohit Gurumukhani, *Extractors for Polynomial Sources over `𝔽₂`*) and proves the
basic structural and probabilistic preliminaries from Sections 1, 3, and 4:

* **Definitions**: seedless extractors (`sections/introduction.tex:16`), polynomial sources
  (`sections/introduction.tex:46`), variety sources (`sections/introduction.tex:51`), polynomial
  NOBF sources (`sections/introduction.tex:59`), sumset sources (`sections/introduction.tex:146`),
  dispersers (`sections/prelims.tex:166`), linear strong seeded extractors
  (`sections/prelims.tex:173`), convex combinations (`sections/prelims.tex:253`), binary Sidon
  sets (`sections/impossibility.tex:17`), and directional derivatives
  (`sections/impossibility.tex:285`).
* **Preliminaries**: `claim_poly_nobf_is_poly_and_variety_source`
  (`claim:poly-nobf-is-variety-source`), `fact_data_processing_inequality`
  (`fact:data-processing-inequality`), `lem_min_entropy_chain_rule` (`lem:min-entropy-chain-rule`),
  `lem_leftover_hash_lemma` (`lem:leftover-hash-lemma`), `cor_nice_corollary_leftover_hash_lemma`
  (`cor:nice-corollary-leftover-hash-lemma`), `fact_convex_combination` (`fact:convex-combination`),
  `cl_data_processing_entropy` (`cl:data-processing-entropy`), and
  `prop_project_source_min_entropy` (`prop:project-source-min-entropy`).
-/

public section

namespace Papers.arxiv_2309_11019

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal NNReal

/-! ### Equivalence between `Fin n → ZMod 2` and `BitString n` -/

/-- Additive equivalence identifying `𝔽₂ⁿ = Fin n → ZMod 2` with `BitString n = Fin n → Bool`. -/
@[expose] def zmod2EquivBitString (n : ℕ) : (Fin n → ZMod 2) ≃+ BitString n where
  toFun v i := bitEquiv (v i)
  invFun x i := bitEquiv.symm (x i)
  left_inv v := funext fun i ↦ bitEquiv.symm_apply_apply (v i)
  right_inv x := funext fun i ↦ bitEquiv.apply_symm_apply (x i)
  map_add' u v := funext fun i ↦ bitEquiv.map_add (u i) (v i)

/-- Coordinate evaluation of `zmod2EquivBitString`. -/
@[simp] theorem zmod2EquivBitString_apply {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    zmod2EquivBitString n v i = bitEquiv (v i) := rfl

/-- Coordinate evaluation of `(zmod2EquivBitString n).symm`. -/
@[simp] theorem zmod2EquivBitString_symm_apply {n : ℕ} (x : BitString n) (i : Fin n) :
    (zmod2EquivBitString n).symm x i = bitEquiv.symm (x i) := rfl

/-- Converting a `BitString n` to `Fin n → ZMod 2` equals `bitVal (ZMod 2)` coordinatewise. -/
theorem zmod2EquivBitString_symm_eq_bitVal {n : ℕ} (x : BitString n) (i : Fin n) :
    (zmod2EquivBitString n).symm x i = bitVal (ZMod 2) (x i) :=
  bitEquiv_symm_apply (x i)

/-! ### Extractors, dispersers, and convex combinations (Sections 1 and 3) -/

/-- A function `ext : BitString n → BitString m` is an `ε`-extractor (seedless) for a class `C`
of distributions over `{0, 1}^n` if `dist (X.map ext) U_m ≤ ε` for every `X ∈ C`
(`sections/introduction.tex:16`). -/
@[expose] def IsSeedlessExtractor {n m : ℕ} (ext : BitString n → BitString m)
    (C : Set (PMF (BitString n))) (ε : ℝ) : Prop :=
  ∀ X ∈ C, dist (X.map ext) (PMF.uniformOfFintype (BitString m)) ≤ ε

/-- A function `disp : BitString n → Bool` is a disperser for a class `C` of distributions over
`{0, 1}^n` if `disp(X)` takes both values `false` and `true` with positive probability for every
`X ∈ C` (`sections/prelims.tex:166`). -/
@[expose] def IsDisperser {n : ℕ} (disp : BitString n → Bool)
    (C : Set (PMF (BitString n))) : Prop :=
  ∀ X ∈ C, (X.map disp).support = Set.univ

/-- A distribution `X` is a convex combination of distributions in `C` if there exists a finite
mixing distribution `μ` over sources `Y i ∈ C` such that `X = μ.bind Y`
(`sections/prelims.tex:253`). -/
@[expose] def IsConvexCombination {α : Type*} (C : Set (PMF α)) (X : PMF α) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (μ : PMF ι) (Y : ι → PMF α),
    (∀ i ∈ μ.support, Y i ∈ C) ∧ X = μ.bind Y

/-- Every element of `C` is a trivial convex combination of `C`. -/
theorem isConvexCombination_of_mem {α : Type*} {C : Set (PMF α)} {X : PMF α} (hX : X ∈ C) :
    IsConvexCombination C X :=
  ⟨Unit, inferInstance, PMF.pure (), fun _ ↦ X, fun _ _ ↦ hX, by simp⟩

/-- Monotonicity of `IsConvexCombination` in the class `C`. -/
theorem IsConvexCombination.mono {α : Type*} {C D : Set (PMF α)} {X : PMF α}
    (hX : IsConvexCombination C X) (hCD : C ⊆ D) : IsConvexCombination D X := by
  obtain ⟨ι, hfin, μ, Y, hY, rfl⟩ := hX
  exact ⟨ι, hfin, μ, Y, fun i hi ↦ hCD (hY i hi), rfl⟩

/-- A linear `(k, ε)`-strong seeded extractor: a strong seeded extractor whose map `x ↦ sExt x y`
is affine (degree `≤ 1`) over `𝔽₂` for every seed `y` (`sections/prelims.tex:173`). -/
@[expose] def IsLinearStrongSeededExtractor {m r : ℕ} {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    (sExt : BitString m → Seed → BitString r) (k ε : ℝ) : Prop :=
  IsStrongExtractor sExt k ε ∧ ∀ y : Seed, IsAffine (fun x ↦ sExt x y)

/-! ### Algebraic sources over `𝔽_q` and `𝔽₂` (Section 1) -/

/-- Evaluation of a tuple of multivariate polynomials `P : Fin n → MvPolynomial (Fin m) F`. -/
@[expose] def evalPolyMap {F : Type*} [CommSemiring F] {m n : ℕ}
    (P : Fin n → MvPolynomial (Fin m) F) (u : Fin m → F) : Fin n → F :=
  fun i ↦ MvPolynomial.eval u (P i)

/-- Coordinate evaluation of `evalPolyMap`. -/
theorem evalPolyMap_apply {F : Type*} [CommSemiring F] {m n : ℕ}
    (P : Fin n → MvPolynomial (Fin m) F) (u : Fin m → F) (i : Fin n) :
    evalPolyMap P u i = MvPolynomial.eval u (P i) := rfl

/-- A degree-`d` polynomial source over `F^n` with explicit input length `m`: the pushforward of
uniform `U_m` on `F^m` by a polynomial map of coordinatewise total degree at most `d`
(`sections/introduction.tex:46`). -/
@[expose] def IsPolySourceWithInputs (F : Type*) [Field F] [Fintype F] {n : ℕ} (d m : ℕ)
    (X : PMF (Fin n → F)) : Prop :=
  ∃ P : Fin n → MvPolynomial (Fin m) F,
    (∀ i, (P i).totalDegree ≤ d) ∧
    X = (PMF.uniformOfFintype (Fin m → F)).map (evalPolyMap P)

/-- A degree-`d` polynomial source over `F^n` with arbitrary input length
(`sections/introduction.tex:46`). -/
@[expose] def IsPolySource (F : Type*) [Field F] [Fintype F] {n : ℕ} (d : ℕ)
    (X : PMF (Fin n → F)) : Prop :=
  ∃ m : ℕ, IsPolySourceWithInputs F d m X

/-- A degree-`d` variety source over `F^n`: uniform over the nonempty common zero locus of a
finite family of polynomials of total degree at most `d` (`sections/introduction.tex:51`). -/
@[expose] def IsVarietySource (F : Type*) [Field F] {n : ℕ} (d : ℕ)
    (X : PMF (Fin n → F)) : Prop :=
  ∃ (m : ℕ) (P : Fin m → MvPolynomial (Fin n) F) (V : Finset (Fin n → F)) (hV : V.Nonempty),
    (∀ i, (P i).totalDegree ≤ d) ∧
    (∀ x, x ∈ V ↔ ∀ i, MvPolynomial.eval x (P i) = 0) ∧
    X = PMF.uniformOfFinset V hV

/-- A degree-`d` polynomial NOBF source over `F^n` with `k` uniform good coordinates and `n - k`
bad coordinates given by degree-`≤ d` polynomials of the good coordinates
(`sections/introduction.tex:59`). -/
@[expose] def IsPolyNOBFSource (F : Type*) [Field F] [Fintype F] {n : ℕ} (d k : ℕ)
    (X : PMF (Fin n → F)) : Prop :=
  ∃ (G : Finset (Fin n)) (_ : G.card = k) (P : Fin n → MvPolynomial G F),
    (∀ i (hi : i ∈ G), P i = MvPolynomial.X ⟨i, hi⟩) ∧
    (∀ i, i ∉ G → (P i).totalDegree ≤ d) ∧
    X = (PMF.uniformOfFintype (G → F)).map (fun u i ↦ MvPolynomial.eval u (P i))

/-- Binary (`𝔽₂`) degree-`d` polynomial source on `BitString n` with input length `m`. -/
@[expose] def IsBinaryPolySourceWithInputs {n : ℕ} (d m : ℕ) (X : PMF (BitString n)) : Prop :=
  IsPolySourceWithInputs (ZMod 2) d m (X.map (zmod2EquivBitString n).symm)

/-- Binary (`𝔽₂`) degree-`d` polynomial source on `BitString n` with arbitrary input length. -/
@[expose] def IsBinaryPolySource {n : ℕ} (d : ℕ) (X : PMF (BitString n)) : Prop :=
  IsPolySource (ZMod 2) d (X.map (zmod2EquivBitString n).symm)

/-- Binary (`𝔽₂`) degree-`d` variety source on `BitString n`. -/
@[expose] def IsBinaryVarietySource {n : ℕ} (d : ℕ) (X : PMF (BitString n)) : Prop :=
  IsVarietySource (ZMod 2) d (X.map (zmod2EquivBitString n).symm)

/-- Binary (`𝔽₂`) degree-`d` polynomial NOBF source on `BitString n` with min-entropy `k`. -/
@[expose] def IsBinaryPolyNOBFSource {n : ℕ} (d k : ℕ) (X : PMF (BitString n)) : Prop :=
  IsPolyNOBFSource (ZMod 2) d k (X.map (zmod2EquivBitString n).symm)

/-- Class of binary degree-`d` polynomial sources on `BitString n` with min-entropy at least `k`. -/
@[expose] def BinaryPolySources (n d : ℕ) (k : ℝ) : Set (PMF (BitString n)) :=
  {X | IsBinaryPolySource d X ∧ k ≤ minEntropy X}

/-- Class of binary degree-`d` polynomial sources on `BitString n` with input length at most `ℓ`
and min-entropy at least `k`. -/
@[expose] def BinaryPolySourcesBounded (n d ℓ : ℕ) (k : ℝ) : Set (PMF (BitString n)) :=
  {X | (∃ m ≤ ℓ, IsBinaryPolySourceWithInputs d m X) ∧ k ≤ minEntropy X}

/-- A `(k₁, k₂)` sumset source over `{0, 1}^n`: `A + B` for independent `A, B` with
`minEntropy A ≥ k₁` and `minEntropy B ≥ k₂` (`sections/introduction.tex:146`). -/
@[expose] def IsSumsetSource {n : ℕ} (k₁ k₂ : ℝ) (X : PMF (BitString n)) : Prop :=
  ∃ A B : PMF (BitString n),
    k₁ ≤ minEntropy A ∧ k₂ ≤ minEntropy B ∧
    X = A.bind fun a ↦ B.map fun b ↦ a + b

/-- Class of `(k, k)` sumset sources over `BitString n`. -/
@[expose] def SumsetSources (n : ℕ) (k : ℝ) : Set (PMF (BitString n)) :=
  {X | IsSumsetSource k k X}

/-! ### Binary Sidon sets and directional derivatives (Section 5) -/

/-- A subset `S ⊆ BitString n` is a Sidon set if no two distinct unordered pairs of distinct
elements have the same sum (`sections/impossibility.tex:17`). -/
@[expose] def IsBinarySidon {n : ℕ} (S : Set (BitString n)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → c ≠ d → ({a, b} : Set (BitString n)) ≠ {c, d} → a + b ≠ c + d

/-- Directional derivative of a Boolean function `p : BitString n → Bool` in direction `a`:
`D_a(p)(x) = p(x) + p(x + a)` (`sections/impossibility.tex:285`). -/
@[expose] def directionalDerivative {n : ℕ} (p : BitString n → Bool) (a : BitString n) :
    BitString n → Bool :=
  fun x ↦ p x + p (x + a)

/-- Directional derivative of a map `P : BitString n → BitString t` in direction `a`:
`D_a(P)(x) = P(x) + P(x + a)` (`sections/impossibility.tex:293`). -/
@[expose] def directionalDerivativeMap {n t : ℕ} (P : BitString n → BitString t)
    (a : BitString n) : BitString n → BitString t :=
  fun x ↦ P x + P (x + a)

/-- Coordinate evaluation of `directionalDerivativeMap`. -/
theorem directionalDerivativeMap_apply {n t : ℕ} (P : BitString n → BitString t)
    (a x : BitString n) (i : Fin t) :
    directionalDerivativeMap P a x i = directionalDerivative (fun z ↦ P z i) a x := rfl

/-! ### Claim 1: Every polynomial NOBF source is both a polynomial source and a variety source -/

/-- A degree-`d` polynomial NOBF source over `F^n` with `k` good coordinates has exact
min-entropy `k * log₂ |F|` (so `k` when `F = ZMod 2`). -/
theorem minEntropy_of_isPolyNOBFSource {F : Type*} [Field F] [Fintype F] {n d k : ℕ}
    {X : PMF (Fin n → F)} (hX : IsPolyNOBFSource F d k X) :
    minEntropy X = (k : ℝ) * Real.logb 2 (Fintype.card F) := by
  classical
  obtain ⟨G, hG, P, hgood, _, rfl⟩ := hX
  let f : (G → F) → (Fin n → F) := fun u i ↦ MvPolynomial.eval u (P i)
  have hf_inj : Function.Injective f := by
    intro u v huv
    funext ⟨i, hi⟩
    have h1 := congrFun huv i
    simp only [f, hgood i hi, MvPolynomial.eval_X] at h1
    exact h1
  let V : Finset (Fin n → F) := Finset.univ.image f
  have hV_ne : V.Nonempty := (Finset.univ_nonempty).image f
  have hmap : (PMF.uniformOfFintype (G → F)).map f = PMF.uniformOfFinset V hV_ne := by
    ext x
    rw [PMF.map_apply, PMF.uniformOfFinset_apply]
    simp only [PMF.uniformOfFintype_apply, V]
    by_cases hx : x ∈ Finset.univ.image f
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
      rw [ite_eq_left (Finset.mem_image_of_mem f (Finset.mem_univ u)),
        tsum_eq_single u (fun u' hu' ↦ ite_eq_right (fun h ↦ hu' (hf_inj h.symm))),
        ite_eq_left rfl, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
    · rw [ite_eq_right hx, tsum_eq_zero_iff]
      intro u
      exact ite_eq_right fun h ↦ hx (by rw [h]; exact Finset.mem_image_of_mem f (Finset.mem_univ u))
  rw [hmap, minEntropy_uniformOfFinset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_coe, hG, Nat.cast_pow, Real.logb_pow]

/-- Pushing forward a PMF by an equivalence evaluates pointwise via precomposition with the
inverse. -/
private theorem pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    p.map e b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    exact ite_eq_right fun h ↦ ha (e.injective (by simpa using h.symm))

/-- A binary degree-`d` polynomial NOBF source with `k` good coordinates has exact
min-entropy `k`. -/
theorem minEntropy_of_isBinaryPolyNOBFSource {n d k : ℕ} {X : PMF (BitString n)}
    (hX : IsBinaryPolyNOBFSource d k X) : minEntropy X = (k : ℝ) := by
  have h1 := minEntropy_of_isPolyNOBFSource hX
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by norm_num
  rw [hcard, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
  have hmap : minEntropy (X.map (zmod2EquivBitString n).symm) = minEntropy X := by
    apply le_antisymm
    · rw [le_minEntropy_iff]
      intro x
      have hle := toReal_apply_le_rpow_neg_minEntropy (X.map (zmod2EquivBitString n).symm)
        ((zmod2EquivBitString n).symm x)
      have heq' : (X.map (zmod2EquivBitString n).symm) ((zmod2EquivBitString n).symm x) = X x := by
        have h := pmf_map_equiv_apply X (zmod2EquivBitString n).symm.toEquiv
          ((zmod2EquivBitString n).symm x)
        have h1 : (X.map (zmod2EquivBitString n).symm) ((zmod2EquivBitString n).symm x) =
            (X.map (zmod2EquivBitString n).symm.toEquiv) ((zmod2EquivBitString n).symm x) := rfl
        rw [h1, h]
        exact congrArg X ((zmod2EquivBitString n).symm.toEquiv.symm_apply_apply x)
      rwa [heq'] at hle
    · exact le_minEntropy_map_of_injOn X (zmod2EquivBitString n).symm.injective.injOn le_rfl
  rwa [hmap] at h1

/-- **Claim 1** (`claim:poly-nobf-is-variety-source`, `sections/introduction.tex:78-93`):
For `1 ≤ d`, every degree-`d` polynomial NOBF source over `𝔽_q^n` is both a degree-`d` polynomial
source and a degree-`d` variety source. -/
theorem claim_poly_nobf_is_poly_and_variety_source {F : Type*} [Field F] [Fintype F]
    {n d k : ℕ} (hd : 1 ≤ d) {X : PMF (Fin n → F)} (hX : IsPolyNOBFSource F d k X) :
    IsPolySource F d X ∧ IsVarietySource F d X := by
  classical
  obtain ⟨G, hG, P, hgood, hbad, rfl⟩ := hX
  let eG : G ≃ Fin k := G.equivFin.trans (finCongr hG)
  constructor
  · -- Part 1: degree-`d` polynomial source on `k` inputs via `eG : G ≃ Fin k`.
    refine ⟨k, fun i ↦ MvPolynomial.rename eG (P i), fun i ↦ ?_, ?_⟩
    · have hdeg : (P i).totalDegree ≤ d := by
        by_cases hi : i ∈ G
        · rw [hgood i hi]
          exact (MvPolynomial.totalDegree_X_le _).trans hd
        · exact hbad i hi
      exact (MvPolynomial.totalDegree_rename_le eG (P i)).trans hdeg
    · let eFun : (Fin k → F) ≃ (G → F) := Equiv.arrowCongr eG.symm (Equiv.refl F)
      have hunif : PMF.uniformOfFintype (G → F) =
          (PMF.uniformOfFintype (Fin k → F)).map eFun := by
        rw [PMF.uniformOfFintype_map_equiv]
      rw [hunif, PMF.map_comp]
      congr 1
      funext u
      funext i
      simp only [Function.comp_apply, evalPolyMap, MvPolynomial.eval_rename]
      congr 1
  · -- Part 2: degree-`d` variety source via `y_j - P_j(y|_G) = 0` for `j ∉ G`.
    let B : Finset (Fin n) := Finset.univ \ G
    let eB : B ≃ Fin B.card := B.equivFin
    let liftG : MvPolynomial G F →ₐ[F] MvPolynomial (Fin n) F :=
      MvPolynomial.rename (Subtype.val : G → Fin n)
    let Q : Fin B.card → MvPolynomial (Fin n) F := fun idx ↦
      MvPolynomial.X (eB.symm idx).1 - liftG (P (eB.symm idx).1)
    let f : (G → F) → (Fin n → F) := fun u i ↦ MvPolynomial.eval u (P i)
    let V : Finset (Fin n → F) := Finset.univ.image f
    have hV_ne : V.Nonempty := Finset.univ_nonempty.image f
    have hf_inj : Function.Injective f := by
      intro u v huv
      funext ⟨i, hi⟩
      have h1 := congrFun huv i
      simp only [f, hgood i hi, MvPolynomial.eval_X] at h1
      exact h1
    refine ⟨B.card, Q, V, hV_ne, fun idx ↦ ?_, fun x ↦ ?_, ?_⟩
    · have hnotG : (eB.symm idx).1 ∉ G := (Finset.mem_sdiff.mp (eB.symm idx).2).2
      have hdeg1 : (MvPolynomial.X (eB.symm idx).1 : MvPolynomial (Fin n) F).totalDegree ≤ d :=
        (MvPolynomial.totalDegree_X_le _).trans hd
      have hdeg2 : (liftG (P (eB.symm idx).1)).totalDegree ≤ d :=
        (MvPolynomial.totalDegree_rename_le Subtype.val _).trans (hbad _ hnotG)
      have hneg : (-liftG (P (eB.symm idx).1)).totalDegree ≤ d := by
        have hmul :
            -liftG (P (eB.symm idx).1) = MvPolynomial.C (-1 : F) * liftG (P (eB.symm idx).1) := by
          simp
        rw [hmul]
        exact (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hdeg2)
      dsimp only [Q]
      rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le hdeg1 hneg)
    · constructor
      · intro hx idx
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
        simp only [Q, map_sub, MvPolynomial.eval_X, liftG, MvPolynomial.eval_rename]
        have hcomp : (f u) ∘ (Subtype.val : G → Fin n) = u := by
          funext ⟨i, hi⟩
          simp [f, hgood i hi]
        rw [hcomp, sub_self]
      · intro hzero
        refine Finset.mem_image.mpr ⟨fun g : G ↦ x g.1, Finset.mem_univ _, ?_⟩
        funext i
        by_cases hi : i ∈ G
        · simp [f, hgood i hi]
        · have hiB : i ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
          have hz := hzero (eB ⟨i, hiB⟩)
          simp only [Q, Equiv.symm_apply_apply, map_sub, MvPolynomial.eval_X, liftG,
            MvPolynomial.eval_rename] at hz
          exact (sub_eq_zero.mp hz).symm
    · ext x
      rw [PMF.map_apply, PMF.uniformOfFinset_apply]
      simp only [PMF.uniformOfFintype_apply, V]
      by_cases hx : x ∈ Finset.univ.image f
      · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
        rw [ite_eq_left (Finset.mem_image_of_mem f (Finset.mem_univ u)),
          tsum_eq_single u (fun u' hu' ↦ ite_eq_right (fun h ↦ hu' (hf_inj h.symm))),
          ite_eq_left rfl, Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
      · rw [ite_eq_right hx, tsum_eq_zero_iff]
        intro u
        exact ite_eq_right fun h ↦
          hx (by rw [h]; exact Finset.mem_image_of_mem f (Finset.mem_univ u))

/-- Binary specialization of Claim 1 (`claim:poly-nobf-is-variety-source`). -/
theorem claim_binary_poly_nobf_is_poly_and_variety_source {n d k : ℕ} (hd : 1 ≤ d)
    {X : PMF (BitString n)} (hX : IsBinaryPolyNOBFSource d k X) :
    IsBinaryPolySource d X ∧ IsBinaryVarietySource d X :=
  claim_poly_nobf_is_poly_and_variety_source hd hX

/-! ### Section 3 basic probability and extractor facts -/

/-- **Fact 3.1 (Data-processing inequality)** (`fact:data-processing-inequality`,
`sections/prelims.tex:20-26`): applying any function cannot increase statistical distance. -/
theorem fact_data_processing_inequality {α β : Type*} [Fintype α] [Fintype β]
    (X X' : PMF α) (f : α → β) :
    dist (X.map f) (X'.map f) ≤ dist X X' :=
  dist_map_le X X' f

/-- **Lemma 3.2 (Min-entropy chain rule)** (`lem:min-entropy-chain-rule`,
`sections/prelims.tex:75-80`): for any joint distribution `J : PMF (α × β)` with marginals
`X = J.map Prod.fst` and `Y = J.map Prod.snd` and any `ε > 0`, conditioning on `Y = y` preserves
min-entropy `H_∞(X) - log₂ |supp(Y)| - log₂ (1 / ε)` with probability at least `1 - ε`. -/
theorem lem_min_entropy_chain_rule {α β : Type*} [Finite α] [Finite β]
    (J : PMF (α × β)) {ε : ℝ} (hε : 0 < ε) :
    1 - ε ≤ ((J.map Prod.snd).toOuterMeasure
      {y | minEntropy (J.map Prod.fst) -
            Real.logb 2 ((Set.toFinite (J.map Prod.snd).support).toFinset.card : ℝ) -
            Real.logb 2 ε⁻¹ ≤
          minEntropy (conditionalSnd (J.map Prod.swap) y)}).toReal := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  set Y := J.map Prod.snd
  set S : Finset β := (Set.toFinite Y.support).toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy⟩ := Y.support_nonempty
    exact ⟨y, (Set.Finite.mem_toFinset _).mpr hy⟩
  have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast hS_ne.card_pos
  set Bad : Set β := {y | (Y y).toReal < ε / S.card}
  have hBad_le : (Y.toOuterMeasure Bad).toReal ≤ ε := by
    rw [toOuterMeasure_apply_toReal]
    calc ∑ y, (if y ∈ Bad then (Y y).toReal else 0)
        ≤ ∑ y ∈ S, (ε / S.card) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_le_sum fun y _ ↦ ?_
            split_ifs with hy
            · exact hy.le
            · exact div_nonneg hε.le hS_pos.le
          · intro y _ hyS
            have h0 : Y y = 0 := by
              rw [PMF.apply_eq_zero_iff]
              intro hmem
              exact hyS ((Set.Finite.mem_toFinset _).mpr hmem)
            simp [h0]
      _ = ε := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hS_pos.ne']
  set Good : Set β := {y | minEntropy (J.map Prod.fst) - Real.logb 2 (S.card : ℝ) -
    Real.logb 2 ε⁻¹ ≤ minEntropy (conditionalSnd (J.map Prod.swap) y)}
  have hsub : Badᶜ ⊆ Good := by
    intro y hy
    have hy_ge : ε / S.card ≤ (Y y).toReal := not_lt.mp hy
    have hmarg_pos : 0 < (Y y).toReal := (div_pos hε hS_pos).trans_le hy_ge
    rw [Set.mem_ofPred_eq, le_minEntropy_iff]
    intro x
    have heq_fst : (J.map Prod.swap).map Prod.fst = Y := by
      simp [Y, PMF.map_comp, Function.comp_def]
    have hmul : Y y * conditionalSnd (J.map Prod.swap) y x = J (x, y) := by
      rw [← heq_fst, marginal_mul_conditionalSnd]
      exact pmf_map_equiv_apply J (Equiv.prodComm α β) (y, x)
    have hle_X : J (x, y) ≤ (J.map Prod.fst) x := apply_le_map_fst J x y
    have hreal : (Y y).toReal * (conditionalSnd (J.map Prod.swap) y x).toReal ≤
        ((J.map Prod.fst) x).toReal := by
      rw [← ENNReal.toReal_mul, hmul]
      exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle_X
    have hx_le : ((J.map Prod.fst) x).toReal ≤ 2 ^ (-minEntropy (J.map Prod.fst)) :=
      toReal_apply_le_rpow_neg_minEntropy _ x
    have hdiv : (conditionalSnd (J.map Prod.swap) y x).toReal ≤
        2 ^ (-minEntropy (J.map Prod.fst)) / (ε / S.card) := by
      calc (conditionalSnd (J.map Prod.swap) y x).toReal
          ≤ ((J.map Prod.fst) x).toReal / (Y y).toReal := (le_div_iff₀ hmarg_pos).mpr (by linarith)
        _ ≤ 2 ^ (-minEntropy (J.map Prod.fst)) / (ε / S.card) :=
            div_le_div₀ (by positivity) hx_le (div_pos hε hS_pos) hy_ge
    refine hdiv.trans_eq ?_
    rw [show -(minEntropy (J.map Prod.fst) - Real.logb 2 (S.card : ℝ) - Real.logb 2 ε⁻¹) =
        (-minEntropy (J.map Prod.fst)) + Real.logb 2 (S.card : ℝ) + Real.logb 2 ε⁻¹ by ring,
      Real.rpow_add two_pos, Real.rpow_add two_pos,
      Real.rpow_logb two_pos (by norm_num) hS_pos,
      Real.rpow_logb two_pos (by norm_num) (inv_pos.mpr hε)]
    field_simp
  have hcomp_le : (Y.toOuterMeasure Goodᶜ).toReal ≤ (Y.toOuterMeasure Bad).toReal := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : y ∈ Goodᶜ
    · rw [ite_eq_left hy, ite_eq_left (Set.compl_subset_comm.mp hsub hy)]
    · rw [ite_eq_right hy]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  have hsum : (Y.toOuterMeasure Good).toReal + (Y.toOuterMeasure Goodᶜ).toReal = 1 := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
    calc _ = ∑ x : β, (Y x).toReal :=
          Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ Good <;> simp [hy]
      _ = 1 := sum_toReal Y
  linarith

/-- **Theorem 3.5 (Leftover Hash Lemma)** (`lem:leftover-hash-lemma`,
`sections/prelims.tex:212-214`): a `2`-universal hash family with output length
`m ≤ k - 2 log₂ (1 / ε)` is a `(k, ε)`-strong seeded extractor. -/
theorem lem_leftover_hash_lemma {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {n m : ℕ} {hash : Seed → BitString n → BitString m}
    (hhash : IsTwoUniversal (PMF.uniformOfFintype Seed) hash)
    {k ε : ℝ} (hε : 0 < ε) (hk : (m : ℝ) + 2 * Real.logb 2 ε⁻¹ ≤ k) :
    IsStrongExtractor (fun x s ↦ hash s x) k ε := by
  have hk' : Real.logb 2 (Fintype.card (BitString m)) + 2 * Real.logb 2 ε⁻¹ ≤ k := by
    rwa [BitString.logb_card]
  have h := hhash.isStrongExtractor_of_logb_le hε hk'
  exact h.mono le_rfl (by linarith)

/-- **Corollary 3.6** (`cor:nice-corollary-leftover-hash-lemma`, `sections/prelims.tex:215-228`):
Multiplication by a uniformly random binary `m × n` matrix is a linear `(k, ε)`-strong seeded
extractor whenever `m ≤ k - 2 log₂ (1 / ε)`. -/
theorem cor_nice_corollary_leftover_hash_lemma (n m : ℕ) {k ε : ℝ} (hε : 0 < ε)
    (hk : (m : ℝ) + 2 * Real.logb 2 ε⁻¹ ≤ k) :
    IsLinearStrongSeededExtractor
      (fun (x : BitString n) (rows : Fin m → BitString n) ↦ LinearHash.hash rows x) k ε := by
  refine ⟨(LinearHash.isStrongExtractor n m hε hk).mono le_rfl (by linarith), fun rows x y z ↦ ?_⟩
  funext i
  simp only [LinearHash.hash, Pi.add_apply, dotProduct_add]

/-- **Fact 3.8** (`fact:convex-combination`, `sections/prelims.tex:258-261`):
An `ε`-extractor for a class `C` is also an `ε`-extractor for any convex combination of `C`. -/
theorem fact_convex_combination {n m : ℕ} {ext : BitString n → BitString m}
    {C : Set (PMF (BitString n))} {ε : ℝ}
    (hext : IsSeedlessExtractor ext C ε) {X : PMF (BitString n)}
    (hX : IsConvexCombination C X) :
    dist (X.map ext) (PMF.uniformOfFintype (BitString m)) ≤ ε := by
  obtain ⟨ι, hfin, μ, Y, hY, rfl⟩ := hX
  rw [PMF.map_bind]
  exact dist_bind_left_le_of_le μ (fun i ↦ (Y i).map ext) _ fun i hi ↦ hext (Y i) (hY i hi)

/-- **Claim 4.4 (Data-processing inequality for min-entropy)** (`cl:data-processing-entropy`,
`sections/constructions.tex:112-120`): applying any deterministic function cannot increase
min-entropy. -/
theorem cl_data_processing_entropy {α β : Type*} (X : PMF α) (f : α → β) :
    minEntropy (X.map f) ≤ minEntropy X := by
  classical
  rw [le_minEntropy_iff]
  intro a
  have hle : X a ≤ (X.map f) (f a) := by
    rw [PMF.map_apply]
    have h1 : (if f a = f a then X a else 0) ≤ ∑' x, if f a = f x then X x else 0 :=
      (CompleteLattice.summable (f := fun x ↦ if f a = f x then X x else 0)).le_tsum a
        (fun _ _ ↦ zero_le)
    simp only [↓reduceIte] at h1
    exact h1
  exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle).trans
    (toReal_apply_le_rpow_neg_minEntropy (X.map f) (f a))

/-- **Claim 4.10 (Projection min-entropy bound)** (`prop:project-source-min-entropy`,
`sections/constructions.tex:255-262`): projecting `X ~ 𝔽₂ⁿ` onto any `n₀` distinct coordinates
gives min-entropy at least `n₀ - (n - H_∞(X))`. -/
theorem prop_project_source_min_entropy {n n₀ : ℕ} (X : PMF (BitString n))
    (coord : Fin n₀ → Fin n) (hcoord : Function.Injective coord) :
    (n₀ : ℝ) - ((n : ℝ) - minEntropy X) ≤ minEntropy (X.map fun x i ↦ x (coord i)) := by
  classical
  have hn₀ : n₀ ≤ n := by
    have := Fintype.card_le_of_injective coord hcoord
    simpa using this
  let proj : BitString n → BitString n₀ := fun x i ↦ x (coord i)
  rw [le_minEntropy_iff]
  intro x₀
  rw [map_apply_toReal]
  have hfiber_card : #(Finset.univ.filter fun x : BitString n ↦ x₀ = proj x) = 2 ^ (n - n₀) := by
    let S : Finset (Fin n) := Finset.univ.image coord
    have hS : #S = n₀ := by rw [Finset.card_image_of_injective _ hcoord, Finset.card_univ,
      Fintype.card_fin]
    have hSc : #Sᶜ = n - n₀ := by rw [Finset.card_compl, Fintype.card_fin, hS]
    let e : {x : BitString n // x₀ = proj x} ≃ (↥Sᶜ → Bool) :=
      { toFun := fun x i ↦ x.1 i.1
        invFun := fun y ↦
          ⟨fun j ↦ if hj : j ∈ S then
              x₀ (Classical.choose (Finset.mem_image.mp hj))
            else y ⟨j, Finset.mem_compl.mpr hj⟩,
           funext fun i ↦ by
             have hiS : coord i ∈ S := Finset.mem_image_of_mem coord (Finset.mem_univ i)
             simp only [proj, hiS, ↓reduceDIte]
             have hch := (Classical.choose_spec (Finset.mem_image.mp hiS)).2
             rw [hcoord hch]⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          apply Subtype.ext
          funext j
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceDIte]
            have hch := (Classical.choose_spec (Finset.mem_image.mp hj)).2
            rw [hx]
            exact congrArg x hch
          · simp only [hj, ↓reduceDIte]
        right_inv := fun y ↦ by
          funext ⟨j, hj⟩
          have hj' : j ∉ S := Finset.mem_compl.mp hj
          simp only [hj', ↓reduceDIte] }
    have hc := Fintype.card_congr e
    rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hSc] at hc
    exact hc
  calc (∑ x : BitString n, if x₀ = proj x then (X x).toReal else 0)
      = ∑ x ∈ Finset.univ.filter (fun x : BitString n ↦ x₀ = proj x), (X x).toReal := by
          rw [Finset.sum_filter]
    _ ≤ ∑ _x ∈ Finset.univ.filter (fun x : BitString n ↦ x₀ = proj x),
          (2 : ℝ) ^ (-minEntropy X) :=
          Finset.sum_le_sum fun x _ ↦ toReal_apply_le_rpow_neg_minEntropy X x
    _ = ((2 : ℝ) ^ (n - n₀)) * (2 : ℝ) ^ (-minEntropy X) := by
          rw [Finset.sum_const, hfiber_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = (2 : ℝ) ^ (-((n₀ : ℝ) - ((n : ℝ) - minEntropy X))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, Nat.cast_sub hn₀]
          congr 1
          ring

/-- Specialization of `prop_project_source_min_entropy` to the prefix projection onto the first
`n₀ ≤ n` bits. -/
theorem minEntropy_prefix_ge {n n₀ : ℕ} (hn₀ : n₀ ≤ n) (X : PMF (BitString n)) :
    (n₀ : ℝ) - ((n : ℝ) - minEntropy X) ≤ minEntropy (X.map fun x ↦ x ∘ Fin.castLE hn₀) :=
  prop_project_source_min_entropy X (Fin.castLE hn₀) (Fin.castLE_injective hn₀)

/-! ### Characterization and counting of binary degree-`≤ d` polynomial maps -/

/-- Every `k`-dimensional `Bool`-submodule `W ≤ BitString n` is `Bool`-linearly isomorphic to
`BitString k`, transported from `ZMod 2` via `toZModSpace`. -/
noncomputable def linearEquivSubmoduleBool {n k : ℕ} (W : Submodule Bool (BitString n))
    (hW : Module.finrank Bool W = k) : BitString k ≃ₗ[Bool] W :=
  let eZ : (Fin k → ZMod 2) ≃ₗ[ZMod 2] submoduleZModIso (Fin n) W :=
    LinearEquiv.ofFinrankEq (Fin k → ZMod 2) (submoduleZModIso (Fin n) W)
      (by rw [Module.finrank_fin_fun, finrank_submoduleZModIso, hW])
  let eW : ↥(submoduleZModIso (Fin n) W) ≃ₛₗ[bitEquiv.toRingHom] W :=
    { toFun := fun z ↦ ⟨(toZModSpace (Fin n)).symm z.1, mem_submoduleZModIso.mp z.2⟩
      invFun := fun x ↦ ⟨toZModSpace (Fin n) x.1,
        mem_submoduleZModIso.mpr (by rw [(toZModSpace (Fin n)).symm_apply_apply]; exact x.2)⟩
      left_inv := fun z ↦ Subtype.ext ((toZModSpace (Fin n)).apply_symm_apply z.1)
      right_inv := fun x ↦ Subtype.ext ((toZModSpace (Fin n)).symm_apply_apply x.1)
      map_add' := fun a b ↦ Subtype.ext (map_add (toZModSpace (Fin n)).symm a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (map_smulₛₗ (toZModSpace (Fin n)).symm c a.1) }
  ((toZModSpace (Fin k)).trans eZ).trans eW

/-- Pointwise evaluation of `MvPolynomial.aeval (fun j x ↦ bitVal (ZMod 2) (x j))` agrees with
`MvPolynomial.eval ((zmod2EquivBitString m).symm u)`. -/
theorem aeval_bitVal_eq_eval {m : ℕ} (p : MvPolynomial (Fin m) (ZMod 2))
    (u : BitString m) :
    MvPolynomial.aeval (fun j (x : BitString m) ↦ bitVal (ZMod 2) (x j)) p u =
      MvPolynomial.eval ((zmod2EquivBitString m).symm u) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Pi.mul_apply, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp,
      zmod2EquivBitString_symm_apply, bitEquiv_symm_apply]

/-- A function `f : BitString m → BitString n` is represented by degree-`≤ d` polynomials over
`𝔽₂` if and only if each coordinate `x ↦ bitEquiv.symm (f x i)` lies in
`lowDegree (ZMod 2) (Fin m) d`. -/
theorem isBinaryPolySourceWithInputs_iff_lowDegree {n d m : ℕ} (X : PMF (BitString n)) :
    IsBinaryPolySourceWithInputs d m X ↔
      ∃ f : BitString m → BitString n,
        (∀ i : Fin n, (fun x ↦ bitEquiv.symm (f x i)) ∈ lowDegree (ZMod 2) (Fin m) d) ∧
        X = (PMF.uniformOfFintype (BitString m)).map f := by
  classical
  constructor
  · rintro ⟨P, hdeg, hmap⟩
    let f : BitString m → BitString n :=
      fun u i ↦ bitEquiv (MvPolynomial.eval ((zmod2EquivBitString m).symm u) (P i))
    refine ⟨f, fun i ↦ ?_, ?_⟩
    · rw [lowDegree_eq_map_restrictTotalDegree]
      refine ⟨P i, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (hdeg i), ?_⟩
      funext u
      simp only [AlgHom.toLinearMap_apply, f, bitEquiv.symm_apply_apply]
      exact aeval_bitVal_eq_eval (P i) u
    · have hXeq : X = (X.map (zmod2EquivBitString n).symm).map (zmod2EquivBitString n) := by
        rw [PMF.map_comp]
        have : (zmod2EquivBitString n ∘ (zmod2EquivBitString n).symm) = id := by
          funext x; simp
        rw [this, PMF.map_id]
      rw [hXeq, hmap, PMF.map_comp]
      have hunif : PMF.uniformOfFintype (Fin m → ZMod 2) =
          (PMF.uniformOfFintype (BitString m)).map (zmod2EquivBitString m).symm.toEquiv := by
        rw [PMF.uniformOfFintype_map_equiv]
      rw [hunif, PMF.map_comp]
      congr 1
  · rintro ⟨f, hlow, rfl⟩
    have hP : ∀ i : Fin n, ∃ p : MvPolynomial (Fin m) (ZMod 2),
        p.totalDegree ≤ d ∧
        ∀ u : BitString m, MvPolynomial.eval ((zmod2EquivBitString m).symm u) p =
          bitEquiv.symm (f u i) := by
      intro i
      have hi := hlow i
      rw [lowDegree_eq_map_restrictTotalDegree] at hi
      obtain ⟨p, hp, hp_eq⟩ := hi
      refine ⟨p, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hp, fun u ↦ ?_⟩
      have h1 := congrFun hp_eq u
      simp only [AlgHom.toLinearMap_apply] at h1
      rw [← h1]
      exact (aeval_bitVal_eq_eval p u).symm
    choose P hdeg hPeval using hP
    refine ⟨P, hdeg, ?_⟩
    rw [PMF.map_comp]
    have hunif : PMF.uniformOfFintype (BitString m) =
        (PMF.uniformOfFintype (Fin m → ZMod 2)).map (zmod2EquivBitString m).toEquiv := by
      rw [PMF.uniformOfFintype_map_equiv]
    rw [hunif, PMF.map_comp]
    congr 1
    funext v
    funext i
    change bitEquiv.symm (f (zmod2EquivBitString m v) i) = MvPolynomial.eval v (P i)
    have h2 := hPeval i (zmod2EquivBitString m v)
    simpa only [AddEquiv.symm_apply_apply] using h2.symm

/-- Number of binary degree-`≤ d` polynomial maps `BitString m → BitString n` equals
`2 ^ (n * #{S : Finset (Fin m) | #S ≤ d})`. -/
theorem card_lowDegree_maps (m n d : ℕ) :
    Nat.card {f : BitString m → BitString n //
      ∀ i : Fin n, (fun x ↦ bitEquiv.symm (f x i)) ∈ lowDegree (ZMod 2) (Fin m) d} =
    2 ^ (n * #{S : Finset (Fin m) | #S ≤ d}) := by
  classical
  let e : {f : BitString m → BitString n //
      ∀ i : Fin n, (fun x ↦ bitEquiv.symm (f x i)) ∈ lowDegree (ZMod 2) (Fin m) d} ≃
      (Fin n → lowDegree (ZMod 2) (Fin m) d) :=
    { toFun := fun f i ↦ ⟨fun x ↦ bitEquiv.symm (f.1 x i), f.2 i⟩
      invFun := fun g ↦
        ⟨fun x i ↦ bitEquiv ((g i).1 x), fun i ↦ by
          have : (fun x ↦ bitEquiv.symm (bitEquiv ((g i).1 x))) = (g i).1 := by
            funext x; exact bitEquiv.symm_apply_apply _
          rw [this]
          exact (g i).2⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        apply Subtype.ext; funext x i; exact bitEquiv.apply_symm_apply _
      right_inv := fun g ↦ by
        funext i; apply Subtype.ext; funext x; exact bitEquiv.symm_apply_apply _ }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  have hcard_low : Fintype.card (lowDegree (ZMod 2) (Fin m) d) =
      2 ^ #{S : Finset (Fin m) | #S ≤ d} := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2, finrank_lowDegree]
  rw [hcard_low, ← pow_mul, mul_comm]

/-- Number of distinct binary degree-`≤ d` polynomial sources on `BitString n` with input length
`m` is at most `2 ^ (n * #{S : Finset (Fin m) | #S ≤ d})`. -/
theorem card_binaryPolySourcesWithInputs_le (m n d : ℕ) :
    ∃ (S : Finset (PMF (BitString n))),
      (∀ X, IsBinaryPolySourceWithInputs d m X ↔ X ∈ S) ∧
      S.card ≤ 2 ^ (n * #{S : Finset (Fin m) | #S ≤ d}) := by
  classical
  let T := {f : BitString m → BitString n //
    ∀ i : Fin n, (fun x ↦ bitEquiv.symm (f x i)) ∈ lowDegree (ZMod 2) (Fin m) d}
  let S : Finset (PMF (BitString n)) :=
    Finset.univ.image fun f : T ↦ (PMF.uniformOfFintype (BitString m)).map f.1
  refine ⟨S, fun X ↦ ?_, ?_⟩
  · rw [isBinaryPolySourceWithInputs_iff_lowDegree]
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨f, hf, hX⟩ ↦ ⟨⟨f, hf⟩, hX.symm⟩, fun ⟨⟨f, hf⟩, hX⟩ ↦ ⟨f, hf, hX.symm⟩⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact (card_lowDegree_maps m n d).le

/-- Increasing input length preserves binary degree-`≤ d` polynomial sources (by ignoring extra
inputs), so `IsBinaryPolySourceWithInputs d m X` for `m ≤ ℓ` implies
`IsBinaryPolySourceWithInputs d ℓ X`. -/
theorem IsBinaryPolySourceWithInputs.mono_inputs {n d m ℓ : ℕ} (hmℓ : m ≤ ℓ)
    {X : PMF (BitString n)} (hX : IsBinaryPolySourceWithInputs d m X) :
    IsBinaryPolySourceWithInputs d ℓ X := by
  obtain ⟨P, hdeg, hmap⟩ := hX
  let emb : Fin m → Fin ℓ := Fin.castLE hmℓ
  refine ⟨fun i ↦ MvPolynomial.rename emb (P i), fun i ↦
    (MvPolynomial.totalDegree_rename_le emb (P i)).trans (hdeg i), ?_⟩
  have hproj : (PMF.uniformOfFintype (Fin ℓ → ZMod 2)).map (fun v : Fin ℓ → ZMod 2 ↦ v ∘ emb) =
      PMF.uniformOfFintype (Fin m → ZMod 2) := by
    let φ : (Fin ℓ → ZMod 2) →+ (Fin m → ZMod 2) :=
      { toFun := fun v ↦ v ∘ emb
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact uniformOfFintype_map_addHom φ (Fin.castLE_injective hmℓ).surjective_comp_right
  rw [hmap, ← hproj, PMF.map_comp]
  congr 1
  funext v
  funext i
  simp only [Function.comp_apply, evalPolyMap, MvPolynomial.eval_rename]

end Papers.arxiv_2309_11019
