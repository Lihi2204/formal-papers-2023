module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Makonzi, "Deformations and
   Simultaneous Resolution of Determinantal Surfaces", arXiv:2309.02982,
   https://arxiv.org/abs/2309.02982, DOI: https://doi.org/10.1093/qmath/haaf044. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import Papers.arxiv_2309_02982.QuiverAlgebras

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Invariant Ring, Cycle Generators, and Deformation Base Comorphism

Formalizes the character grading and vertex-torus invariant rings of `mathscrR k p` and
`deformedRepCoordRing k p hp γ`, the equivalence between torus invariants and weight-zero pieces
over any infinite field, cycle generation of the invariant ring, finite generating sets `S₁`, `S₂`,
`S₃`, the deformation base comorphism `π* : k[Δ] → R^G`, and exact weight-piece fiber base change
for `γ ∈ Δ` (`arXiv:2309.02982`, `\label{lemcyclesgen}`, `\label{invariantringgens}`,
`\label{lemmainvargens}`, `\label{SimRes}`, `\label{fibreabovegamma}`) under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2309_02982

universe u

section LocalUnfoldAPI
private theorem torusChar_eq {k : Type u} [CommMonoid k] {p : Fin 3 → ℕ} (μ : TorusG k p)
    (w : WeightMap p) : torusChar k μ w = ∏ v : StarVertex p, (μ v) ^ (w v) := rfl
private theorem vertexWeight_eq {p : Fin 3 → ℕ} (v : StarVertex p) :
    vertexWeight p v = Pi.single v 1 := rfl
private theorem arrowWeight_eq {p : Fin 3 → ℕ} (e : DoubledArrow p) :
    arrowWeight p e = vertexWeight p (doubledArrowHead p e) -
      vertexWeight p (doubledArrowTail p e) := rfl
private theorem monomialWeight_eq {p : Fin 3 → ℕ} (d : DoubledArrow p →₀ ℕ) :
    monomialWeight p d = Finsupp.weight (arrowWeight p) d := rfl
private theorem monomialWeight_add {p : Fin 3 → ℕ} (d₁ d₂ : DoubledArrow p →₀ ℕ) :
    monomialWeight p (d₁ + d₂) = monomialWeight p d₁ + monomialWeight p d₂ :=
  map_add (Finsupp.weight (arrowWeight p)) d₁ d₂
private theorem monomialWeight_zero {p : Fin 3 → ℕ} : monomialWeight p 0 = 0 :=
  map_zero (Finsupp.weight (arrowWeight p))
private theorem monomialWeight_single {p : Fin 3 → ℕ} (e : DoubledArrow p) :
    monomialWeight p (Finsupp.single e 1) = arrowWeight p e := by
  rw [monomialWeight_eq]; simp [Finsupp.weight_apply]
private theorem doubledArrowTail_inl {p : Fin 3 → ℕ} (a : StarArrow p) :
    doubledArrowTail p (.inl a) = arrowSource p a.1 a.2 := rfl
private theorem doubledArrowTail_inr {p : Fin 3 → ℕ} (a : StarArrow p) :
    doubledArrowTail p (.inr a) = arrowTarget p a.1 a.2 := rfl
private theorem doubledArrowHead_inl {p : Fin 3 → ℕ} (a : StarArrow p) :
    doubledArrowHead p (.inl a) = arrowTarget p a.1 a.2 := rfl
private theorem doubledArrowHead_inr {p : Fin 3 → ℕ} (a : StarArrow p) :
    doubledArrowHead p (.inr a) = arrowSource p a.1 a.2 := rfl
private theorem arrowSource_eq {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) :
    arrowSource p s j = if hj : 0 < j.1 then .arm s ⟨j.1 - 1, by omega⟩ else .top := rfl
private theorem arrowTarget_eq {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) :
    arrowTarget p s j = if hj : j.1 + 1 < p s then .arm s ⟨j.1, by omega⟩ else .bot := rfl
private theorem downPoly_eq (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (s : Fin 3) :
    downPoly k p s = ∏ j : Fin (p s), dVar k s j := rfl
private theorem upPoly_eq (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (s : Fin 3) :
    upPoly k p s = ∏ j : Fin (p s), uVar k s j := rfl
private theorem deformedArmPoly_eq (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (γ : DeformParams k p) (s : Fin 3) (i : Fin (p s - 1)) :
    deformedArmPoly k γ s i = twoCycle k s ⟨i.1, by omega⟩ - twoCycle k s ⟨i.1 + 1, by omega⟩ -
      MvPolynomial.C (γ.arm s i) := rfl
private theorem deltaUniversalParams_A_eq (k : Type u) [CommRing k] (p : Fin 3 → ℕ) :
    (deltaUniversalParams k p).A = ∑ i : Fin (p 1 - 1), MvPolynomial.X (.arm 1 i) -
      ∑ i : Fin (p 0 - 1), MvPolynomial.X (.arm 0 i) - MvPolynomial.X .a := rfl
private theorem deltaUniversalParams_B_eq (k : Type u) [CommRing k] (p : Fin 3 → ℕ) :
    (deltaUniversalParams k p).B = ∑ i : Fin (p 1 - 1), MvPolynomial.X (.arm 1 i) -
      ∑ i : Fin (p 2 - 1), MvPolynomial.X (.arm 2 i) - MvPolynomial.X .b := rfl
private theorem deltaEvalHom_C (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (γ : DeformParams k p) (c : k) : deltaEvalHom k γ (MvPolynomial.C c) = c := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
private theorem deltaEvalHom_X_arm (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (γ : DeformParams k p) (s : Fin 3) (i : Fin (p s - 1)) :
    deltaEvalHom k γ (MvPolynomial.X (.arm s i)) = γ.arm s i := MvPolynomial.aeval_X _ _
private theorem deltaEvalHom_X_a (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (γ : DeformParams k p) : deltaEvalHom k γ (MvPolynomial.X .a) = γ.a :=
  MvPolynomial.aeval_X _ _
private theorem deltaEvalHom_X_b (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (γ : DeformParams k p) : deltaEvalHom k γ (MvPolynomial.X .b) = γ.b :=
  MvPolynomial.aeval_X _ _
private theorem sum_fin_sub_aux {G : Type*} [AddCommGroup G] :
    ∀ (n : ℕ) (f : ℕ → G), ∑ i : Fin n, (f i.1 - f (i.1 + 1)) = f 0 - f n
  | 0, _ => by simp
  | n + 1, f => by rw [Fin.sum_univ_castSucc]; simp [sum_fin_sub_aux n f]
end LocalUnfoldAPI

/-! ### Weight Grading and Torus Invariant Subalgebras -/
section WeightGrading
variable (k : Type u) [CommRing k]
/-- Character-weight grading on `mathscrR k p` descended from `repCoordRing k p`. -/
noncomputable def mathscrRGrading (p : Fin 3 → ℕ) :
    WeightMap p → @Submodule k (mathscrR k p) _ _ Algebra.toModule :=
  TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.weightedHomogeneousSubmodule k (arrowWeight p))
    (Ideal.span {canonicalRelPoly k p})
/-- Internal `GradedAlgebra` structure on `mathscrR k p` by torus character weights. -/
@[instance_reducible]
noncomputable def gradedAlgebraMathscrR (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    GradedAlgebra (mathscrRGrading k p) :=
  let _ := MvPolynomial.weightedGradedAlgebra k (arrowWeight p)
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
    (MvPolynomial.weightedHomogeneousSubmodule k (arrowWeight p))
    (Ideal.span {canonicalRelPoly k p}) (canonicalRelIdeal_isHomogeneous k hp)
/-- The deformed 2-cycle ideal `deformedRepIdeal k p hp γ` is homogeneous for `mathscrRGrading`. -/
theorem deformedRepIdeal_isHomogeneous (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) :
    let _ := gradedAlgebraMathscrR k p hp
    (deformedRepIdeal k p hp γ).IsHomogeneous (mathscrRGrading k p) := by
  let _ := gradedAlgebraMathscrR k p hp
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨0, TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    ((MvPolynomial.mem_weightedHomogeneousSubmodule k (arrowWeight p) 0 f).mpr
      (deformedTwoCyclePolys_isWeightedHomogeneous k hp γ hf))⟩
/-- Character-weight grading on `deformedRepCoordRing k p hp γ` descended from `mathscrR k p`. -/
noncomputable def deformedRepGrading (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    WeightMap p → @Submodule k (deformedRepCoordRing k p hp γ) _ _ Algebra.toModule :=
  TauCeti.GradedAlgebra.quotientPiece (mathscrRGrading k p) (deformedRepIdeal k p hp γ)
/-- Internal `GradedAlgebra` structure on `deformedRepCoordRing k p hp γ`. -/
@[instance_reducible]
noncomputable def gradedAlgebraDeformedRep (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) : GradedAlgebra (deformedRepGrading k p hp γ) :=
  let _ := gradedAlgebraMathscrR k p hp
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
    (mathscrRGrading k p) (deformedRepIdeal k p hp γ) (deformedRepIdeal_isHomogeneous k p hp γ)
/-- Weight-zero subalgebra of `mathscrR k p` (well-defined over any commutative ring `k`). -/
noncomputable def mathscrRWeightZero (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    Subalgebra k (mathscrR k p) :=
  let _ := gradedAlgebraMathscrR k p hp
  SetLike.GradeZero.subalgebra (mathscrRGrading k p)
/-- Membership in `mathscrRWeightZero` is equivalent to membership in the weight-zero piece. -/
@[simp] theorem mem_mathscrRWeightZero_iff (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (x : mathscrR k p) : x ∈ mathscrRWeightZero k p hp ↔ x ∈ mathscrRGrading k p 0 := Iff.rfl
/-- Weight-zero subalgebra of `deformedRepCoordRing k p hp γ`. -/
noncomputable def deformedRepWeightZero (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) : Subalgebra k (deformedRepCoordRing k p hp γ) :=
  let _ := gradedAlgebraDeformedRep k p hp γ
  SetLike.GradeZero.subalgebra (deformedRepGrading k p hp γ)
/-- Membership in `deformedRepWeightZero` is equivalent to membership in the weight-zero piece. -/
@[simp] theorem mem_deformedRepWeightZero_iff (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) (x : deformedRepCoordRing k p hp γ) :
    x ∈ deformedRepWeightZero k p hp γ ↔ x ∈ deformedRepGrading k p hp γ 0 := Iff.rfl
/-- Torus invariant subalgebra of `mathscrR k p` under `TorusG k p`. -/
noncomputable def mathscrRG (p : Fin 3 → ℕ) [Fact (∀ i, 0 < p i)] :
    Subalgebra k (mathscrR k p) :=
  FixedPoints.subalgebra k (mathscrR k p) (TorusG k p)
/-- Torus invariant subalgebra of `deformedRepCoordRing k p hp γ` under `TorusG k p`. -/
noncomputable def deformedRepG (p : Fin 3 → ℕ) {hp : ∀ i, 0 < p i} (γ : DeformParams k p) :
    Subalgebra k (deformedRepCoordRing k p hp γ) :=
  FixedPoints.subalgebra k (deformedRepCoordRing k p hp γ) (TorusG k p)
/-- Elements of `mathscrRGrading k p w` scale under `torusMathscrRHom` by `torusChar k μ w`. -/
theorem torusMathscrRHom_of_mem_grading {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) (μ : TorusG k p)
    {w : WeightMap p} {x : mathscrR k p} (hx : x ∈ mathscrRGrading k p w) :
    torusMathscrRHom k hp μ x = ((torusChar k μ w : kˣ) : k) • x := by
  obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  have hhom := (MvPolynomial.mem_weightedHomogeneousSubmodule k (arrowWeight p) w f).mp hf
  change torusMathscrRHom k hp μ (mathscrRMk k p f) = _
  rw [torusMathscrRHom_mk, torusAction_of_isWeightedHomogeneous k μ hhom, MvPolynomial.C_mul',
    map_smul]; rfl
/-- Elements of `deformedRepGrading k p hp γ w` scale under `torusDeformedRepHom` by
`torusChar k μ w`. -/
theorem torusDeformedRepHom_of_mem_grading {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i)
    (γ : DeformParams k p) (μ : TorusG k p) {w : WeightMap p}
    {x : deformedRepCoordRing k p hp γ} (hx : x ∈ deformedRepGrading k p hp γ w) :
    torusDeformedRepHom k hp γ μ x = ((torusChar k μ w : kˣ) : k) • x := by
  obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  rw [torusDeformedRepHom_mk, torusMathscrRHom_of_mem_grading k hp μ hy]
  exact map_smul (Ideal.Quotient.mkₐ k (deformedRepIdeal k p hp γ)) _ y
end WeightGrading

section InvariantEquivWeightZero
private theorem torusChar_zero {k : Type u} [CommMonoid k] {p : Fin 3 → ℕ} (μ : TorusG k p) :
    torusChar k μ 0 = 1 := by simp [torusChar_eq]
private theorem torusChar_mulSingle {k : Type u} [CommMonoid k] {p : Fin 3 → ℕ}
    (v : StarVertex p) (t : kˣ) (w : WeightMap p) :
    torusChar k (Pi.mulSingle v t) w = t ^ (w v) := by
  rw [torusChar_eq, Finset.prod_eq_single v]
  · simp
  · intro u _ huv; simp [Pi.mulSingle_eq_of_ne huv]
  · intro hv; exact (hv (Finset.mem_univ v)).elim
private theorem exists_unit_zpow_ne_one {k : Type u} [Field k] [Infinite k] {m : ℤ}
    (hm : m ≠ 0) : ∃ t : kˣ, t ^ m ≠ 1 := by
  classical
  let n : ℕ := m.natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
  let f : Polynomial k := Polynomial.X ^ n - 1
  have hf : f ≠ 0 := fun h0 => by
    have hc : f.coeff n = 0 := by rw [h0, Polynomial.coeff_zero]
    simp [f, Polynomial.coeff_one, hn] at hc
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert (0 : k) f.roots.toFinset)
  have hc0 : c ≠ 0 := fun h => by subst h; exact hc (Finset.mem_insert_self 0 _)
  have hroot : ¬ f.IsRoot c := fun hr =>
    hc (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr hr)))
  refine ⟨Units.mk0 c hc0, fun h1 => hroot ?_⟩
  have hpow : (Units.mk0 c hc0) ^ n = 1 := by
    rcases Int.natAbs_eq m with hpos | hneg
    · have : (Units.mk0 c hc0) ^ (n : ℤ) = 1 := by rwa [← hpos]
      simpa using this
    · have : ((Units.mk0 c hc0) ^ (n : ℤ))⁻¹ = 1 := by rw [← zpow_neg, ← hneg]; exact h1
      simpa using inv_eq_one.mp this
  have hc_pow : c ^ n = 1 := by simpa using congrArg (Units.val : kˣ → k) hpow
  simp [Polynomial.IsRoot, f, hc_pow]
private theorem fixedPoints_eq_gradeZero_of_torusChar {k : Type u} [Field k] [Infinite k]
    {p : Fin 3 → ℕ} {A : Type*} [CommRing A] [Algebra k A]
    (𝒜 : WeightMap p → Submodule k A) [GradedAlgebra 𝒜]
    [MulSemiringAction (TorusG k p) A] [SMulCommClass (TorusG k p) k A]
    (hact : ∀ (μ : TorusG k p) (w : WeightMap p) (a : A),
      a ∈ 𝒜 w → μ • a = ((torusChar k μ w : kˣ) : k) • a) :
    FixedPoints.subalgebra k A (TorusG k p) = SetLike.GradeZero.subalgebra 𝒜 := by
  classical
  ext x; rw [FixedPoints.mem_subalgebra]
  change (∀ μ : TorusG k p, μ • x = x) ↔ x ∈ 𝒜 0
  refine ⟨fun hfix => ?_, fun hx μ => ?_⟩
  swap
  · rw [hact μ 0 x hx, torusChar_zero, Units.val_one, one_smul]
  let d := DirectSum.decompose 𝒜 x
  have hproj (μ : TorusG k p) (w : WeightMap p) :
      ((torusChar k μ w : kˣ) : k) • (d w : A) = (d w : A) := by
    have hsmul : μ • x = ∑ u ∈ d.support, ((torusChar k μ u : kˣ) : k) • (d u : A) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun u _ => hact μ u (d u : A) (d u).2
    have happly := congrArg (GradedRing.proj 𝒜 w) ((hfix μ).symm.trans hsmul)
    rw [GradedRing.proj_apply, map_sum] at happly
    have hterm (u : WeightMap p) :
        GradedRing.proj 𝒜 w (((torusChar k μ u : kˣ) : k) • (d u : A)) =
          if u = w then ((torusChar k μ u : kˣ) : k) • (d u : A) else 0 := by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem 𝒜 (Submodule.smul_mem _ _ (d u).2)]
      split_ifs with huw
      · subst huw; simp
      · simp [DirectSum.of_eq_of_ne _ _ _ (Ne.symm huw)]
    simp only [hterm, Finset.sum_ite_eq'] at happly
    by_cases hw : w ∈ d.support
    · simp only [hw, ↓reduceIte] at happly; exact happly.symm
    · have hd0 : d w = 0 := by simpa [DFinsupp.mem_support_iff] using hw
      simp [hd0]
  have hzero (w : WeightMap p) (hw : w ≠ 0) : (d w : A) = 0 := by
    have ⟨v, hv⟩ : ∃ v : StarVertex p, w v ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    obtain ⟨t, ht⟩ := exists_unit_zpow_ne_one (k := k) hv
    have hchar : ((torusChar k (Pi.mulSingle v t) w : kˣ) : k) - 1 ≠ 0 := by
      rw [torusChar_mulSingle, sub_ne_zero]; exact fun h => ht (Units.ext (by simpa using h))
    have hscal : (((torusChar k (Pi.mulSingle v t) w : kˣ) : k) - 1) • (d w : A) = 0 := by
      rw [sub_smul, one_smul, hproj (Pi.mulSingle v t) w, sub_self]
    simpa [smul_smul, inv_mul_cancel₀ hchar] using
      congrArg ((((torusChar k (Pi.mulSingle v t) w : kˣ) : k) - 1)⁻¹ • ·) hscal
  have hx_eq : x = (d 0 : A) := by
    rw [← DirectSum.sum_support_decompose 𝒜 x]
    by_cases h0 : (0 : WeightMap p) ∈ d.support
    · exact Finset.sum_eq_single 0 (fun w _ hw => hzero w hw) (fun h => (h h0).elim)
    · have hd0 : d 0 = 0 := by simpa [DFinsupp.mem_support_iff] using h0
      rw [hd0, ZeroMemClass.coe_zero]
      exact Finset.sum_eq_zero fun w hw => hzero w fun hw0 => h0 (hw0 ▸ hw)
  exact hx_eq ▸ (d 0).2
/-- Over an infinite field, `mathscrRG k p` equals the weight-zero subalgebra `mathscrRWeightZero`.
-/
theorem mathscrRG_eq_mathscrRWeightZero (k : Type u) [Field k] [Infinite k] (p : Fin 3 → ℕ)
    [Fact (∀ i, 0 < p i)] : mathscrRG k p = mathscrRWeightZero k p Fact.out := by
  let _ := gradedAlgebraMathscrR k p Fact.out
  exact fixedPoints_eq_gradeZero_of_torusChar (mathscrRGrading k p)
    fun μ _ _ hx => torusMathscrRHom_of_mem_grading k Fact.out μ hx
/-- Over an infinite field, `deformedRepG k p γ` equals `deformedRepWeightZero k p hp γ`. -/
theorem deformedRepG_eq_deformedRepWeightZero (k : Type u) [Field k] [Infinite k]
    (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (γ : DeformParams k p) :
    deformedRepG k p γ = deformedRepWeightZero k p hp γ := by
  let _ := gradedAlgebraDeformedRep k p hp γ
  exact fixedPoints_eq_gradeZero_of_torusChar (deformedRepGrading k p hp γ)
    fun μ _ _ hx => torusDeformedRepHom_of_mem_grading k hp γ μ hx
end InvariantEquivWeightZero

/-! ### Path Monomials and Cycle Generation -/
section CycleGeneration
variable (k : Type u) [CommRing k]
private def toStarVertex {p : Fin 3 → ℕ} (u : DoubledStarQuiver p) : StarVertex p := u
/-- Convert a doubled-quiver morphism to its corresponding `DoubledArrow p` index. -/
def homToDoubledArrow (p : Fin 3 → ℕ) {u v : DoubledStarQuiver p} (e : u ⟶ v) : DoubledArrow p :=
  (doubledArrowEquiv p).symm ⟨u, v, e⟩
private theorem doubledArrowTail_homToDoubledArrow (p : Fin 3 → ℕ) {u v : DoubledStarQuiver p}
    (e : u ⟶ v) : doubledArrowTail p (homToDoubledArrow p e) = toStarVertex u := by
  rcases e with ⟨a, hsrc, _⟩ | ⟨a, _, htgt⟩
  · exact hsrc
  · exact htgt
private theorem doubledArrowHead_homToDoubledArrow (p : Fin 3 → ℕ) {u v : DoubledStarQuiver p}
    (e : u ⟶ v) : doubledArrowHead p (homToDoubledArrow p e) = toStarVertex v := by
  rcases e with ⟨a, _, htgt⟩ | ⟨a, hsrc, _⟩
  · exact htgt
  · exact hsrc
private theorem homToDoubledArrow_homOfEq (p : Fin 3 → ℕ) {u v u' v' : DoubledStarQuiver p}
    (e : u ⟶ v) (hu : u = u') (hv : v = v') :
    homToDoubledArrow p (Quiver.homOfEq e hu hv) = homToDoubledArrow p e := by
  subst hu; subst hv; rfl
/-- Convert a `DoubledArrow p` index to the corresponding morphism in `DoubledStarQuiver p`. -/
def doubledArrowToHom (p : Fin 3 → ℕ) (e : DoubledArrow p) :
    (Quiver.Symmetrify.of.obj (doubledArrowTail p e) : DoubledStarQuiver p) ⟶
      Quiver.Symmetrify.of.obj (doubledArrowHead p e) :=
  match e with | .inl a => downHom p a.1 a.2 | .inr a => upHom p a.1 a.2
private theorem homToDoubledArrow_doubledArrowToHom (p : Fin 3 → ℕ) (e : DoubledArrow p) :
    homToDoubledArrow p (doubledArrowToHom p e) = e := by cases e <;> rfl
/-- Exponent vector in `DoubledArrow p →₀ ℕ` recording arrow multiplicities along a path. -/
noncomputable def pathExp (p : Fin 3 → ℕ) {u : DoubledStarQuiver p} :
    ∀ {v : DoubledStarQuiver p}, Quiver.Path u v → (DoubledArrow p →₀ ℕ)
  | _, .nil => 0
  | _, .cons q e => pathExp p q + Finsupp.single (homToDoubledArrow p e) 1
private theorem pathExp_cast (p : Fin 3 → ℕ) {u v u' v' : DoubledStarQuiver p}
    (hu : u = u') (hv : v = v') (q : Quiver.Path u v) :
    pathExp p (q.cast hu hv) = pathExp p q := by subst hu; subst hv; rfl
private theorem monomialWeight_pathExp (p : Fin 3 → ℕ) {u v : DoubledStarQuiver p}
    (q : Quiver.Path u v) :
    monomialWeight p (pathExp p q) =
      vertexWeight p (toStarVertex v) - vertexWeight p (toStarVertex u) := by
  induction q with
  | nil => simp [pathExp, monomialWeight_zero]
  | cons q e ih =>
    rw [pathExp, monomialWeight_add, ih, monomialWeight_single, arrowWeight_eq,
      doubledArrowHead_homToDoubledArrow, doubledArrowTail_homToDoubledArrow]; abel
/-- Commutative path monomial in `repCoordRing k p` for a path in `DoubledStarQuiver p`. -/
noncomputable def pathMonomial (p : Fin 3 → ℕ) {u : DoubledStarQuiver p} :
    ∀ {v : DoubledStarQuiver p}, Quiver.Path u v → repCoordRing k p
  | _, .nil => 1
  | _, .cons q e => pathMonomial p q * MvPolynomial.X (homToDoubledArrow p e)
/-- The trivial path has path monomial `1`. -/
@[simp] theorem pathMonomial_nil (p : Fin 3 → ℕ) (u : DoubledStarQuiver p) :
    pathMonomial k p (Quiver.Path.nil : Quiver.Path u u) = 1 := rfl
/-- Appending an arrow multiplies `pathMonomial` by its indeterminate. -/
@[simp] theorem pathMonomial_cons (p : Fin 3 → ℕ) {u v w : DoubledStarQuiver p}
    (q : Quiver.Path u v) (e : v ⟶ w) :
    pathMonomial k p (q.cons e) = pathMonomial k p q * MvPolynomial.X (homToDoubledArrow p e) :=
  rfl
/-- Path concatenation corresponds to multiplication of path monomials. -/
@[simp] theorem pathMonomial_comp (p : Fin 3 → ℕ) {u v w : DoubledStarQuiver p}
    (q₁ : Quiver.Path u v) (q₂ : Quiver.Path v w) :
    pathMonomial k p (q₁.comp q₂) = pathMonomial k p q₁ * pathMonomial k p q₂ := by
  induction q₂ with
  | nil => simp
  | cons q e ih => rw [Quiver.Path.comp_cons, pathMonomial_cons, ih, pathMonomial_cons, mul_assoc]
/-- Every `pathMonomial` is the unit-coefficient monomial of its exponent vector `pathExp`. -/
theorem pathMonomial_eq_monomial_pathExp (p : Fin 3 → ℕ) {u v : DoubledStarQuiver p}
    (q : Quiver.Path u v) : pathMonomial k p q = MvPolynomial.monomial (pathExp p q) (1 : k) := by
  induction q with
  | nil => simp [pathExp]
  | cons q e ih =>
    rw [pathMonomial_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, pathExp]
/-- `pathMonomial k p q` is weighted homogeneous of character `vertexWeight p v - vertexWeight p u`.
-/
theorem pathMonomial_isWeightedHomogeneous (p : Fin 3 → ℕ) {u v : StarVertex p}
    (q : Quiver.Path (Quiver.Symmetrify.of.obj u) (Quiver.Symmetrify.of.obj v)) :
    (pathMonomial k p q).IsWeightedHomogeneous (arrowWeight p)
      (vertexWeight p v - vertexWeight p u) := by
  rw [pathMonomial_eq_monomial_pathExp]
  exact MvPolynomial.isWeightedHomogeneous_monomial (arrowWeight p) (pathExp p q) 1
    (monomialWeight_pathExp p q)
/-- Every closed cycle monomial has weight `0`. -/
theorem cycleMonomial_isWeightedHomogeneous (p : Fin 3 → ℕ) (v : StarVertex p)
    (c : Quiver.Path (Quiver.Symmetrify.of.obj v) (Quiver.Symmetrify.of.obj v)) :
    (pathMonomial k p c).IsWeightedHomogeneous (arrowWeight p) 0 := by
  simpa using pathMonomial_isWeightedHomogeneous k p c
/-- Every closed cycle monomial is invariant under `TorusG k p`. -/
theorem torusAction_cycleMonomial (p : Fin 3 → ℕ) (μ : TorusG k p) (v : StarVertex p)
    (c : Quiver.Path (Quiver.Symmetrify.of.obj v) (Quiver.Symmetrify.of.obj v)) :
    μ • pathMonomial k p c = pathMonomial k p c := by
  rw [torusAction_of_isWeightedHomogeneous k μ (cycleMonomial_isWeightedHomogeneous k p v c),
    torusChar_zero, Units.val_one, map_one, one_mul]
/-- Set of images of all closed cycle monomials inside `mathscrR k p`. -/
noncomputable def cycleImageSet (p : Fin 3 → ℕ) : Set (mathscrR k p) :=
  { x : mathscrR k p | ∃ (v : StarVertex p)
      (c : Quiver.Path (Quiver.Symmetrify.of.obj v) (Quiver.Symmetrify.of.obj v)),
      x = mathscrRMk k p (pathMonomial k p c) }
private theorem inDeg_eq_outDeg_of_weight_zero {p : Fin 3 → ℕ} {d : DoubledArrow p →₀ ℕ}
    (hd : monomialWeight p d = 0) (v : StarVertex p) :
    (∑ e ∈ d.support with doubledArrowHead p e = v, (d e : ℤ)) =
      (∑ e ∈ d.support with doubledArrowTail p e = v, (d e : ℤ)) := by
  have hv := congrFun hd v
  rw [monomialWeight_eq, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply] at hv
  simp only [Pi.zero_apply, Pi.smul_apply, nsmul_eq_mul, arrowWeight_eq, Pi.sub_apply,
    vertexWeight_eq, Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, eq_comm (a := v)] at hv
  rw [Finset.sum_filter, Finset.sum_filter]; linarith
private theorem exists_outArrow_of_inArrow {p : Fin 3 → ℕ} {d : DoubledArrow p →₀ ℕ}
    (hd : monomialWeight p d = 0) {e : DoubledArrow p} (he : e ∈ d.support) :
    ∃ e' ∈ d.support, doubledArrowTail p e' = doubledArrowHead p e := by
  have hpos : (0 : ℤ) < ∑ a ∈ d.support with doubledArrowHead p a = doubledArrowHead p e,
      (d a : ℤ) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)))
      (Finset.single_le_sum (fun a _ => Nat.cast_nonneg (d a)) (Finset.mem_filter.mpr ⟨he, rfl⟩))
  rw [inDeg_eq_outDeg_of_weight_zero hd] at hpos
  by_contra hnone; push Not at hnone
  rw [Finset.filter_eq_empty_iff.mpr hnone, Finset.sum_empty] at hpos; exact lt_irrefl 0 hpos
private def walkPath {p : Fin 3 → ℕ} (seq : ℕ → DoubledArrow p)
    (hhead : ∀ n, doubledArrowHead p (seq n) = doubledArrowTail p (seq (n + 1))) (i : ℕ) :
    (m : ℕ) → Quiver.Path (Quiver.Symmetrify.of.obj (doubledArrowTail p (seq i)))
      (Quiver.Symmetrify.of.obj (doubledArrowTail p (seq (i + m))))
  | 0 => .nil
  | m + 1 => (walkPath seq hhead i m).cons (Quiver.homOfEq (doubledArrowToHom p (seq (i + m)))
      rfl (congrArg Quiver.Symmetrify.of.obj (hhead (i + m))))
private theorem pathExp_walkPath {p : Fin 3 → ℕ} (seq : ℕ → DoubledArrow p)
    (hhead : ∀ n, doubledArrowHead p (seq n) = doubledArrowTail p (seq (n + 1))) (i : ℕ) :
    ∀ m, pathExp p (walkPath seq hhead i m) = ∑ r ∈ Finset.range m, Finsupp.single (seq (i + r)) 1
  | 0 => by simp [walkPath, pathExp]
  | m + 1 => by
    rw [Finset.sum_range_succ, ← pathExp_walkPath seq hhead i m, walkPath, pathExp,
      homToDoubledArrow_homOfEq, homToDoubledArrow_doubledArrowToHom]
private theorem exists_simple_cycle_le {p : Fin 3 → ℕ} {d : DoubledArrow p →₀ ℕ}
    (hd : monomialWeight p d = 0) (hne : d ≠ 0) :
    ∃ (v : StarVertex p)
      (c : Quiver.Path (Quiver.Symmetrify.of.obj v) (Quiver.Symmetrify.of.obj v)),
      pathExp p c ≤ d ∧ pathExp p c ≠ 0 := by
  classical
  have hsupp : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  let e₀ : { e : DoubledArrow p // e ∈ d.support } := ⟨hsupp.choose, hsupp.choose_spec⟩
  let step : { e : DoubledArrow p // e ∈ d.support } → { e : DoubledArrow p // e ∈ d.support } :=
    fun x => ⟨(exists_outArrow_of_inArrow hd x.2).choose,
      (exists_outArrow_of_inArrow hd x.2).choose_spec.1⟩
  let seqSub : ℕ → { e : DoubledArrow p // e ∈ d.support } := fun n => step^[n] e₀
  let seq : ℕ → DoubledArrow p := fun n => (seqSub n).1
  have hhead (n : ℕ) : doubledArrowHead p (seq n) = doubledArrowTail p (seq (n + 1)) := by
    change doubledArrowHead p (step^[n] e₀).1 = doubledArrowTail p (step^[n + 1] e₀).1
    rw [Function.iterate_succ_apply']
    exact (exists_outArrow_of_inArrow hd (step^[n] e₀).2).choose_spec.2.symm
  have hrep : ∃ j : ℕ, ∃ i < j, doubledArrowTail p (seq i) = doubledArrowTail p (seq j) := by
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun r : Fin (Fintype.card (StarVertex p) + 1) => doubledArrowTail p (seq r.1)) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact ⟨b.1, a.1, h, heq⟩
    · exact ⟨a.1, b.1, h, heq.symm⟩
  let j := Nat.find hrep
  obtain ⟨i, hij, hvij⟩ := Nat.find_spec hrep
  have hdistinct : ∀ a b, a < b → b < j →
      doubledArrowTail p (seq a) ≠ doubledArrowTail p (seq b) :=
    fun a b hab hbj heq => Nat.find_min hrep hbj ⟨a, hab, heq⟩
  have hcast : Quiver.Symmetrify.of.obj (doubledArrowTail p (seq (i + (j - i)))) =
      Quiver.Symmetrify.of.obj (doubledArrowTail p (seq i)) := by
    rw [Nat.add_sub_cancel' (le_of_lt hij), hvij]
  let c := (walkPath seq hhead i (j - i)).cast rfl hcast
  have hceval (e : DoubledArrow p) : pathExp p c e =
      ∑ r ∈ Finset.range (j - i), (Finsupp.single (seq (i + r)) 1) e := by
    rw [pathExp_cast, pathExp_walkPath]; exact map_sum (Finsupp.applyAddHom e) _ _
  refine ⟨doubledArrowTail p (seq i), c, fun e => ?_, fun h0 => ?_⟩
  · rw [hceval]
    by_cases he : ∃ r ∈ Finset.range (j - i), seq (i + r) = e
    · obtain ⟨r, hr, rfl⟩ := he
      rw [Finset.sum_eq_single r]
      · simp only [Finsupp.single_eq_same]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (seqSub (i + r)).2)
      · intro r' hr' hne'
        rw [Finsupp.single_eq_of_ne]; intro hseq
        have hteq := congrArg (doubledArrowTail p) hseq; rw [Finset.mem_range] at hr hr'
        rcases lt_or_gt_of_ne hne' with hlt | hlt
        · exact hdistinct (i + r') (i + r) (by omega) (by omega) hteq.symm
        · exact hdistinct (i + r) (i + r') (by omega) (by omega) hteq
      · intro h; exact (h hr).elim
    · push Not at he
      rw [Finset.sum_eq_zero fun r hr => Finsupp.single_eq_of_ne (Ne.symm (he r hr))]
      exact Nat.zero_le _
  · have hval := congrArg (fun f : DoubledArrow p →₀ ℕ => f (seq i)) h0
    rw [hceval, Finsupp.coe_zero, Pi.zero_apply] at hval
    have hge : 1 ≤ ∑ r ∈ Finset.range (j - i), (Finsupp.single (seq (i + r)) 1) (seq i) :=
      calc 1 = (Finsupp.single (seq (i + 0)) 1) (seq i) := by simp
        _ ≤ ∑ r ∈ Finset.range (j - i), (Finsupp.single (seq (i + r)) 1) (seq i) :=
          Finset.single_le_sum (f := fun r => (Finsupp.single (seq (i + r)) 1) (seq i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.sub_pos_of_lt hij))
    omega
private theorem sum_sub_weight_zero {p : Fin 3 → ℕ} {d e : DoubledArrow p →₀ ℕ} (hle : e ≤ d)
    (hd : monomialWeight p d = 0) (he : monomialWeight p e = 0) :
    monomialWeight p (d - e) = 0 := by
  have h := congrArg (monomialWeight p) (tsub_add_cancel_of_le hle)
  rw [monomialWeight_add, he, add_zero, hd] at h; exact h
/-- Every weight-zero monomial in `repCoordRing k p` is a product of closed cycle monomials. -/
theorem exists_prod_cycleMonomial_eq_monomial (p : Fin 3 → ℕ) {d : DoubledArrow p →₀ ℕ}
    (hd : monomialWeight p d = 0) :
    ∃ L : List (Σ v : StarVertex p,
        Quiver.Path (Quiver.Symmetrify.of.obj v) (Quiver.Symmetrify.of.obj v)),
      (L.map fun x => pathMonomial k p x.2).prod = MvPolynomial.monomial d (1 : k) := by
  suffices ∀ n : ℕ, ∀ d : DoubledArrow p →₀ ℕ, d.sum (fun _ m => m) = n →
      monomialWeight p d = 0 →
      ∃ L : List (Σ v : StarVertex p,
          Quiver.Path (Quiver.Symmetrify.of.obj v) (Quiver.Symmetrify.of.obj v)),
        (L.map fun x => pathMonomial k p x.2).prod = MvPolynomial.monomial d (1 : k) from
    this (d.sum fun _ m => m) d rfl hd
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d hn hdw; by_cases hd0 : d = 0
    · exact ⟨[], by simp [hd0]⟩
    · obtain ⟨v, c, hle, hne⟩ := exists_simple_cycle_le hdw hd0
      have hcw : monomialWeight p (pathExp p c) = 0 := by simpa using monomialWeight_pathExp p c
      have hsum_add : (d - pathExp p c).sum (fun _ m => m) +
          (pathExp p c).sum (fun _ m => m) = d.sum (fun _ m => m) := by
        rw [← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), tsub_add_cancel_of_le hle]
      have hcpos : 0 < (pathExp p c).sum (fun _ m => m) := by
        obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.mpr hne
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he))
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) he)
      obtain ⟨L, hL⟩ := ih ((d - pathExp p c).sum fun _ m => m) (by omega)
        (d - pathExp p c) rfl (sum_sub_weight_zero hle hdw hcw)
      refine ⟨⟨v, c⟩ :: L, ?_⟩
      rw [List.map_cons, List.prod_cons, hL, pathMonomial_eq_monomial_pathExp,
        MvPolynomial.monomial_mul_monomial, mul_one, add_comm, tsub_add_cancel_of_le hle]
/-- Over any commutative ring `k`, `mathscrRWeightZero k p hp` is generated by closed cycles. -/
theorem mathscrRWeightZero_eq_adjoin_cycles (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    mathscrRWeightZero k p hp = Algebra.adjoin k (cycleImageSet k p) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp
      ((mem_mathscrRWeightZero_iff k p hp x).mp hx)
    have hhom := (MvPolynomial.mem_weightedHomogeneousSubmodule k (arrowWeight p) 0 f).mp hf
    clear hf hx; change mathscrRMk k p f ∈ Algebra.adjoin k (cycleImageSet k p)
    induction hhom using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
    | monomial d r hd =>
      have hsm : MvPolynomial.monomial d r = r • MvPolynomial.monomial d (1 : k) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, map_smul]; refine Subalgebra.smul_mem _ ?_ r
      obtain ⟨L, hL⟩ := exists_prod_cycleMonomial_eq_monomial k p hd
      rw [← hL, map_list_prod]; refine list_prod_mem fun y hy => ?_
      rw [List.mem_map] at hy; obtain ⟨z, hz, rfl⟩ := hy
      rw [List.mem_map] at hz; obtain ⟨⟨v, c⟩, _, rfl⟩ := hz
      exact Algebra.subset_adjoin ⟨v, c, rfl⟩
  · refine Algebra.adjoin_le ?_; rintro _ ⟨v, c, rfl⟩
    change mathscrRMk k p (pathMonomial k p c) ∈ mathscrRGrading k p 0
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
      ((MvPolynomial.mem_weightedHomogeneousSubmodule k (arrowWeight p) 0 _).mpr
        (cycleMonomial_isWeightedHomogeneous k p v c))
end CycleGeneration

/-- Over an infinite field, `mathscrRG k p` is generated by closed cycles in `DoubledStarQuiver p`.
-/
theorem lemma_cycles_generate_invariantRing (k : Type u) [Field k] [Infinite k] (p : Fin 3 → ℕ)
    [Fact (∀ i, 0 < p i)] : mathscrRG k p = Algebra.adjoin k (cycleImageSet k p) := by
  rw [mathscrRG_eq_mathscrRWeightZero, mathscrRWeightZero_eq_adjoin_cycles]

/-! ### Finite Generating Sets `S₁`, `S₂`, `S₃` -/
section FiniteGenerators
variable (k : Type u) [CommRing k]
private theorem sum_arm_upWeight {p : Fin 3 → ℕ} {s : Fin 3} (hs : 0 < p s) :
    ∑ j : Fin (p s), arrowWeight p (.inr ⟨s, j⟩) = vertexWeight p .top - vertexWeight p .bot := by
  have hc : ∑ j : Fin (p s), arrowWeight p (.inr ⟨s, j⟩) = ∑ j : Fin (p s),
      (vertexWeight p (armVertex p s j.1) - vertexWeight p (armVertex p s (j.1 + 1))) :=
    Finset.sum_congr rfl fun j _ => by
      simp [arrowWeight_eq, doubledArrowHead_inr, doubledArrowTail_inr, arrowSource_eq_armVertex,
        arrowTarget_eq_armVertex]
  rw [hc, sum_fin_sub_aux (p s) (fun m => vertexWeight p (armVertex p s m)),
    armVertex_zero, armVertex_self p s hs]
private theorem sum_arm_downWeight {p : Fin 3 → ℕ} {s : Fin 3} (hs : 0 < p s) :
    ∑ j : Fin (p s), arrowWeight p (.inl ⟨s, j⟩) = vertexWeight p .bot - vertexWeight p .top := by
  have hc : ∑ j : Fin (p s), arrowWeight p (.inl ⟨s, j⟩) =
      -(∑ j : Fin (p s), arrowWeight p (.inr ⟨s, j⟩)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by
      simp [arrowWeight_eq, doubledArrowHead_inl, doubledArrowTail_inl, doubledArrowHead_inr,
        doubledArrowTail_inr]
  rw [hc, sum_arm_upWeight hs, neg_sub]
/-- Upward arm product `U_s` is weighted homogeneous of character `top - bot`. -/
theorem upPoly_isWeightedHomogeneous {p : Fin 3 → ℕ} {s : Fin 3} (hs : 0 < p s) :
    (upPoly k p s).IsWeightedHomogeneous (arrowWeight p)
      (vertexWeight p .top - vertexWeight p .bot) := by
  rw [← sum_arm_upWeight hs]
  exact MvPolynomial.IsWeightedHomogeneous.prod Finset.univ _ _ fun j _ =>
    MvPolynomial.isWeightedHomogeneous_X _ _ _
/-- First finite generating set `S₁` of `mathscrR^G`: all 2-cycles and all `D_i U_l`. -/
noncomputable def genSetS1 (p : Fin 3 → ℕ) : Set (mathscrR k p) :=
  (Set.range fun a : StarArrow p => mathscrRMk k p (twoCycle k a.1 a.2)) ∪
    (Set.range fun ij : Fin 3 × Fin 3 => mathscrRMk k p (downPoly k p ij.1 * upPoly k p ij.2))
/-- Reduced generating set `S₂` obtained by dropping `D_i U_i` and `D_3 U_l`. -/
noncomputable def genSetS2 (p : Fin 3 → ℕ) : Set (mathscrR k p) :=
  (Set.range fun a : StarArrow p => mathscrRMk k p (twoCycle k a.1 a.2)) ∪
    {mathscrRMk k p (downPoly k p 0 * upPoly k p 1),
     mathscrRMk k p (downPoly k p 0 * upPoly k p 2),
     mathscrRMk k p (downPoly k p 1 * upPoly k p 0),
     mathscrRMk k p (downPoly k p 1 * upPoly k p 2)}
/-- Minimal generating set `S₃` consisting of all 2-cycles together with `D₁U₂, D₂U₁, D₂U₃`. -/
noncomputable def genSetS3 (p : Fin 3 → ℕ) : Set (mathscrR k p) :=
  (Set.range fun a : StarArrow p => mathscrRMk k p (twoCycle k a.1 a.2)) ∪
    {mathscrRMk k p (downPoly k p 0 * upPoly k p 1),
     mathscrRMk k p (downPoly k p 1 * upPoly k p 0),
     mathscrRMk k p (downPoly k p 1 * upPoly k p 2)}
private theorem arrowSource_eq_top_iff {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) :
    arrowSource p s j = .top ↔ j.1 = 0 := by
  rw [arrowSource_eq]; split_ifs with hj
  · exact ⟨by rintro ⟨⟩, by omega⟩
  · exact ⟨fun _ => by omega, fun _ => rfl⟩
private theorem arrowTarget_ne_top {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) :
    arrowTarget p s j ≠ .top := by rw [arrowTarget_eq]; split_ifs <;> rintro ⟨⟩
private theorem arrowSource_eq_arm_iff {p : Fin 3 → ℕ} (s s' : Fin 3) (j : Fin (p s))
    (i : Fin (p s' - 1)) : arrowSource p s j = .arm s' i ↔ s = s' ∧ j.1 = i.1 + 1 := by
  rw [arrowSource_eq]; split_ifs with hj
  · refine ⟨by rintro ⟨⟩; refine ⟨rfl, ?_⟩; dsimp; omega,
      by rintro ⟨rfl, h⟩; congr 1; apply Fin.ext; dsimp; omega⟩
  · exact ⟨by rintro ⟨⟩, by rintro ⟨_, h⟩; omega⟩
private theorem arrowTarget_eq_arm_iff {p : Fin 3 → ℕ} (s s' : Fin 3) (j : Fin (p s))
    (i : Fin (p s' - 1)) : arrowTarget p s j = .arm s' i ↔ s = s' ∧ j.1 = i.1 := by
  rw [arrowTarget_eq]; split_ifs with hj
  · exact ⟨by rintro ⟨⟩; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, h⟩; congr 1; exact Fin.ext h⟩
  · exact ⟨by rintro ⟨⟩, by rintro ⟨rfl, h⟩; omega⟩
private theorem weight_eval_zero {p : Fin 3 → ℕ} {d : DoubledArrow p →₀ ℕ}
    (hd : monomialWeight p d = 0) (v : StarVertex p) :
    (∑ a : StarArrow p, (d (.inl a) : ℤ) *
        ((if v = arrowTarget p a.1 a.2 then (1 : ℤ) else 0) -
         (if v = arrowSource p a.1 a.2 then (1 : ℤ) else 0))) +
    (∑ a : StarArrow p, (d (.inr a) : ℤ) *
        ((if v = arrowSource p a.1 a.2 then (1 : ℤ) else 0) -
         (if v = arrowTarget p a.1 a.2 then (1 : ℤ) else 0))) = 0 := by
  have hv := congrFun hd v
  rw [monomialWeight_eq, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp),
    Finset.sum_apply, Fintype.sum_sum_type] at hv
  simpa only [Pi.zero_apply, Pi.smul_apply, nsmul_eq_mul, arrowWeight_eq, Pi.sub_apply,
    vertexWeight_eq, Pi.single_apply, doubledArrowHead_inl, doubledArrowTail_inl,
    doubledArrowHead_inr, doubledArrowTail_inr] using hv
private theorem arm_flux_const {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) {d : DoubledArrow p →₀ ℕ}
    (hd : monomialWeight p d = 0) (s : Fin 3) (j : Fin (p s)) :
    (d (.inl ⟨s, j⟩) : ℤ) - (d (.inr ⟨s, j⟩) : ℤ) =
      (d (.inl ⟨s, ⟨0, hp s⟩⟩) : ℤ) - (d (.inr ⟨s, ⟨0, hp s⟩⟩) : ℤ) := by
  obtain ⟨m, hm⟩ := j
  induction m with
  | zero => rfl
  | succ m ih =>
    let i : Fin (p s - 1) := ⟨m, by omega⟩
    have hv := weight_eval_zero hd (.arm s i)
    have ht (a : StarArrow p) : StarVertex.arm s i = arrowTarget p a.1 a.2 ↔
        a = ⟨s, ⟨m, by omega⟩⟩ := by
      rcases a with ⟨s', j'⟩; rw [eq_comm, arrowTarget_eq_arm_iff]
      exact ⟨by rintro ⟨rfl, h⟩; congr 1; exact Fin.ext h, by rintro ⟨⟩; exact ⟨rfl, rfl⟩⟩
    have hs (a : StarArrow p) : StarVertex.arm s i = arrowSource p a.1 a.2 ↔
        a = ⟨s, ⟨m + 1, by omega⟩⟩ := by
      rcases a with ⟨s', j'⟩; rw [eq_comm, arrowSource_eq_arm_iff]
      exact ⟨by rintro ⟨rfl, h⟩; congr 1; exact Fin.ext h, by rintro ⟨⟩; exact ⟨rfl, rfl⟩⟩
    simp only [ht, hs, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv
    have := ih (by omega); linarith
private theorem sum_top_flux_eq_zero {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i)
    {d : DoubledArrow p →₀ ℕ} (hd : monomialWeight p d = 0) :
    ∑ s : Fin 3, ((d (.inl ⟨s, ⟨0, hp s⟩⟩) : ℤ) - (d (.inr ⟨s, ⟨0, hp s⟩⟩) : ℤ)) = 0 := by
  have hv := weight_eval_zero hd .top
  have htop (f : StarArrow p → ℤ) :
      ∑ a : StarArrow p, f a * (if StarVertex.top = arrowSource p a.1 a.2 then (1 : ℤ) else 0) =
        ∑ s : Fin 3, f ⟨s, ⟨0, hp s⟩⟩ := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (⟨0, hp s⟩ : Fin (p s))]
    · simp [arrowSource_zero p s (hp s)]
    · intro j _ hj; simp [show StarVertex.top ≠ arrowSource p s j from
        fun h => hj (Fin.ext ((arrowSource_eq_top_iff s j).mp h.symm))]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [Ne.symm (arrowTarget_ne_top _ _), ↓reduceIte, zero_sub, sub_zero, mul_neg,
    Finset.sum_neg_distrib, htop] at hv
  rw [Finset.sum_sub_distrib]; linarith
private noncomputable def twoCycleExp (p : Fin 3 → ℕ) (s : Fin 3) (j : Fin (p s)) :
    DoubledArrow p →₀ ℕ :=
  Finsupp.single (.inl ⟨s, j⟩) 1 + Finsupp.single (.inr ⟨s, j⟩) 1
private noncomputable def armPairExp (p : Fin 3 → ℕ) (i l : Fin 3) : DoubledArrow p →₀ ℕ :=
  (∑ j : Fin (p i), Finsupp.single (.inl ⟨i, j⟩) 1) +
    (∑ j : Fin (p l), Finsupp.single (.inr ⟨l, j⟩) 1)
private theorem monomial_armPairExp (p : Fin 3 → ℕ) (i l : Fin 3) :
    MvPolynomial.monomial (armPairExp p i l) (1 : k) = downPoly k p i * upPoly k p l := by
  have hprod {n : ℕ} (s : Finset (Fin n)) (f : Fin n → DoubledArrow p) :
      MvPolynomial.monomial (∑ x ∈ s, Finsupp.single (f x) 1) (1 : k) =
        ∏ x ∈ s, MvPolynomial.X (f x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one]
  rw [armPairExp, ← mul_one (1 : k), ← MvPolynomial.monomial_mul_monomial, hprod, hprod]; rfl
private theorem monomialWeight_armPairExp {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i) (i l : Fin 3) :
    monomialWeight p (armPairExp p i l) = 0 := by
  rw [armPairExp, monomialWeight_add, monomialWeight_eq, monomialWeight_eq, map_sum, map_sum]
  simp only [← monomialWeight_eq, monomialWeight_single, sum_arm_downWeight (hp i),
    sum_arm_upWeight (hp l)]; abel
private theorem monomial_mem_adjoin_S1 {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i)
    {d : DoubledArrow p →₀ ℕ} (hd : monomialWeight p d = 0) :
    mathscrRMk k p (MvPolynomial.monomial d 1) ∈ Algebra.adjoin k (genSetS1 k p) := by
  suffices ∀ n : ℕ, ∀ d : DoubledArrow p →₀ ℕ, d.sum (fun _ m => m) = n →
      monomialWeight p d = 0 →
      mathscrRMk k p (MvPolynomial.monomial d 1) ∈ Algebra.adjoin k (genSetS1 k p) from
    this (d.sum fun _ m => m) d rfl hd
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d hn hdw; by_cases hd0 : d = 0
    · simp [hd0]
    · by_cases h2 : ∃ a : StarArrow p, 0 < d (.inl a) ∧ 0 < d (.inr a)
      · obtain ⟨⟨s, j⟩, hdn, hup⟩ := h2
        have hle : twoCycleExp p s j ≤ d := fun e => by
          simp only [twoCycleExp, Finsupp.add_apply, Finsupp.single_apply]
          by_cases h1 : Sum.inl ⟨s, j⟩ = e
          · subst h1; simp; omega
          · by_cases h2' : Sum.inr ⟨s, j⟩ = e
            · subst h2'; simp [h1]; omega
            · simp [h1, h2']
        have h2w : monomialWeight p (twoCycleExp p s j) = 0 := by
          rw [twoCycleExp, monomialWeight_add, monomialWeight_single, monomialWeight_single,
            arrowWeight_eq, arrowWeight_eq, doubledArrowHead_inl, doubledArrowTail_inl,
            doubledArrowHead_inr, doubledArrowTail_inr]; abel
        have hsum_add : (d - twoCycleExp p s j).sum (fun _ m => m) +
            (twoCycleExp p s j).sum (fun _ m => m) = d.sum (fun _ m => m) := by
          rw [← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), tsub_add_cancel_of_le hle]
        have h2sum : (twoCycleExp p s j).sum (fun _ m => m) = 2 := by
          simp [twoCycleExp, Finsupp.sum_add_index']
        have hrec := ih ((d - twoCycleExp p s j).sum fun _ m => m) (by omega)
          (d - twoCycleExp p s j) rfl (sum_sub_weight_zero hle hdw h2w)
        rw [← tsub_add_cancel_of_le hle, ← mul_one (1 : k), ← MvPolynomial.monomial_mul_monomial,
          map_mul, show MvPolynomial.monomial (twoCycleExp p s j) (1 : k) = twoCycle k s j from by
            rw [twoCycleExp, ← mul_one (1 : k), ← MvPolynomial.monomial_mul_monomial]; rfl]
        exact mul_mem hrec (Algebra.subset_adjoin (.inl ⟨⟨s, j⟩, rfl⟩))
      · push Not at h2
        let φ : Fin 3 → ℤ := fun s =>
          (d (.inl ⟨s, ⟨0, hp s⟩⟩) : ℤ) - (d (.inr ⟨s, ⟨0, hp s⟩⟩) : ℤ)
        have hφ_const s j : (d (.inl ⟨s, j⟩) : ℤ) - (d (.inr ⟨s, j⟩) : ℤ) = φ s :=
          arm_flux_const hp hdw s j
        have hφ_sum : φ 0 + φ 1 + φ 2 = 0 := by
          have := sum_top_flux_eq_zero hp hdw; rwa [Fin.sum_univ_three] at this
        have hφ_nz : ∃ s : Fin 3, φ s ≠ 0 := by
          obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.mpr hd0
          have hepos : 0 < d e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
          rcases e with ⟨s, j⟩ | ⟨s, j⟩
          · exact ⟨s, by have := Nat.le_zero.mp (h2 ⟨s, j⟩ hepos); have := hφ_const s j; omega⟩
          · refine ⟨s, ?_⟩
            have : d (.inl ⟨s, j⟩) = 0 := by
              by_contra hne; exact absurd (h2 ⟨s, j⟩ (Nat.pos_of_ne_zero hne)) (by omega)
            have := hφ_const s j; omega
        obtain ⟨i, hi⟩ : ∃ i : Fin 3, 0 < φ i := by
          by_contra hall; push Not at hall
          have h0 := hall 0; have h1 := hall 1; have h2' := hall 2
          obtain ⟨s, hs⟩ := hφ_nz
          fin_cases s
          · change φ 0 ≠ 0 at hs; omega
          · change φ 1 ≠ 0 at hs; omega
          · change φ 2 ≠ 0 at hs; omega
        obtain ⟨l, hl⟩ : ∃ l : Fin 3, φ l < 0 := by
          by_contra hall; push Not at hall
          have h0 := hall 0; have h1 := hall 1; have h2' := hall 2
          obtain ⟨s, hs⟩ := hφ_nz
          fin_cases s
          · change φ 0 ≠ 0 at hs; omega
          · change φ 1 ≠ 0 at hs; omega
          · change φ 2 ≠ 0 at hs; omega
        have happ (e : DoubledArrow p) (m : ℕ) (f : Fin m → DoubledArrow p) :
            (∑ j' : Fin m, Finsupp.single (f j') 1) e =
              ∑ j' : Fin m, (Finsupp.single (f j') 1) e :=
          map_sum (Finsupp.applyAddHom e) _ _
        have hle : armPairExp p i l ≤ d := fun e => by
          rw [armPairExp, Finsupp.add_apply, happ, happ]; simp only [Finsupp.single_apply]
          rcases e with ⟨s, j⟩ | ⟨s, j⟩
          · simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, add_zero]
            by_cases his : i = s
            · subst his; rw [Finset.sum_eq_single j]
              · simp; have := hφ_const i j; omega
              · intro j' _ hj'; simp [hj']
              · intro h; exact (h (Finset.mem_univ j)).elim
            · rw [Finset.sum_eq_zero fun _ _ => by simp [his]]; exact Nat.zero_le _
          · simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, zero_add]
            by_cases hls : l = s
            · subst hls; rw [Finset.sum_eq_single j]
              · simp; have := hφ_const l j; omega
              · intro j' _ hj'; simp [hj']
              · intro h; exact (h (Finset.mem_univ j)).elim
            · rw [Finset.sum_eq_zero fun _ _ => by simp [hls]]; exact Nat.zero_le _
        have hsum_add : (d - armPairExp p i l).sum (fun _ m => m) +
            (armPairExp p i l).sum (fun _ m => m) = d.sum (fun _ m => m) := by
          rw [← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), tsub_add_cancel_of_le hle]
        have hpairpos : 0 < (armPairExp p i l).sum (fun _ m => m) := by
          let e₀ : DoubledArrow p := .inl ⟨i, ⟨0, hp i⟩⟩
          have h1 : 1 ≤ armPairExp p i l e₀ := by
            rw [armPairExp, Finsupp.add_apply, happ, happ]
            calc 1 = (Finsupp.single e₀ 1) e₀ := by simp
              _ ≤ ∑ j' : Fin (p i), (Finsupp.single (.inl ⟨i, j'⟩) 1) e₀ :=
                Finset.single_le_sum (f := fun j' : Fin (p i) =>
                  (Finsupp.single (.inl ⟨i, j'⟩) 1) e₀) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_univ ⟨0, hp i⟩)
              _ ≤ _ := Nat.le_add_right _ _
          exact lt_of_lt_of_le (show 0 < armPairExp p i l e₀ by omega)
            (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr (by omega)))
        have hrec := ih ((d - armPairExp p i l).sum fun _ m => m) (by omega)
          (d - armPairExp p i l) rfl
          (sum_sub_weight_zero hle hdw (monomialWeight_armPairExp hp i l))
        rw [← tsub_add_cancel_of_le hle, ← mul_one (1 : k), ← MvPolynomial.monomial_mul_monomial,
          map_mul, monomial_armPairExp]
        exact mul_mem hrec (Algebra.subset_adjoin (.inr ⟨(i, l), rfl⟩))
/-- Every closed cycle monomial lies in the `k`-subalgebra generated by `genSetS1 k p`. -/
theorem cycleMonomial_mem_adjoin_S1 (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (v : StarVertex p)
    (c : Quiver.Path (Quiver.Symmetrify.of.obj v) (Quiver.Symmetrify.of.obj v)) :
    mathscrRMk k p (pathMonomial k p c) ∈ Algebra.adjoin k (genSetS1 k p) := by
  rw [pathMonomial_eq_monomial_pathExp]
  exact monomial_mem_adjoin_S1 k hp (by simpa using monomialWeight_pathExp p c)
/-- Over any commutative ring `k`, `mathscrRWeightZero k p hp` is generated by `genSetS1 k p`. -/
theorem mathscrRWeightZero_eq_adjoin_S1 (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    mathscrRWeightZero k p hp = Algebra.adjoin k (genSetS1 k p) := by
  apply le_antisymm
  · rw [mathscrRWeightZero_eq_adjoin_cycles]
    exact Algebra.adjoin_le (by rintro _ ⟨v, c, rfl⟩; exact cycleMonomial_mem_adjoin_S1 k p hp v c)
  · refine Algebra.adjoin_le ?_
    rintro _ (⟨a, rfl⟩ | ⟨⟨i, l⟩, rfl⟩)
    · change mathscrRMk k p _ ∈ mathscrRGrading k p 0
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
        ((MvPolynomial.mem_weightedHomogeneousSubmodule k (arrowWeight p) 0 _).mpr
          (twoCycle_isWeightedHomogeneous k a.1 a.2))
    · change mathscrRMk k p _ ∈ mathscrRGrading k p 0
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
        ((MvPolynomial.mem_weightedHomogeneousSubmodule k (arrowWeight p) 0 _).mpr (by
          simpa [sub_add_sub_cancel, sub_self] using
            (downPoly_isWeightedHomogeneous k (hp i)).mul (upPoly_isWeightedHomogeneous k (hp l))))
/-- On each arm `s`, `D_s U_s` is the product of the 2-cycles along arm `s`. -/
theorem downPoly_mul_upPoly_self (p : Fin 3 → ℕ) (s : Fin 3) :
    downPoly k p s * upPoly k p s = ∏ j : Fin (p s), twoCycle k s j := by
  rw [downPoly_eq, upPoly_eq, ← Finset.prod_mul_distrib]; rfl
/-- In `mathscrR k p`, the canonical relation gives `D₃ = D₂ - D₁`. -/
theorem mathscrRMk_downPoly_two (p : Fin 3 → ℕ) :
    mathscrRMk k p (downPoly k p 2) =
      mathscrRMk k p (downPoly k p 1) - mathscrRMk k p (downPoly k p 0) := by
  have h0 : mathscrRMk k p (downPoly k p 0 - downPoly k p 1 + downPoly k p 2) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
  rw [map_add, map_sub] at h0; linear_combination h0
private theorem mathscrRMk_downPoly_two_mul_upPoly (p : Fin 3 → ℕ) (l : Fin 3) :
    mathscrRMk k p (downPoly k p 2 * upPoly k p l) =
      mathscrRMk k p (downPoly k p 1 * upPoly k p l) -
      mathscrRMk k p (downPoly k p 0 * upPoly k p l) := by
  rw [map_mul, map_mul, map_mul, mathscrRMk_downPoly_two]; ring
/-- In `mathscrR k p`, `genSetS3 k p` and `genSetS2 k p` generate the same `k`-subalgebra. -/
theorem lemma_adjoin_S3_eq_S2 (p : Fin 3 → ℕ) :
    Algebra.adjoin k (genSetS3 k p) = Algebra.adjoin k (genSetS2 k p) := by
  apply le_antisymm
  · refine Algebra.adjoin_mono ?_; rintro x (hx | hx)
    · exact .inl hx
    · rcases hx with rfl | rfl | rfl <;> simp [genSetS2]
  · refine Algebra.adjoin_le ?_; rintro x (⟨a, rfl⟩ | hx)
    · exact Algebra.subset_adjoin (.inl ⟨a, rfl⟩)
    · rcases hx with rfl | rfl | rfl | rfl
      · exact Algebra.subset_adjoin (.inr (by simp))
      · have heq : mathscrRMk k p (downPoly k p 0 * upPoly k p 2) =
            mathscrRMk k p (downPoly k p 1 * upPoly k p 2) -
            mathscrRMk k p (downPoly k p 2 * upPoly k p 2) := by
          linear_combination mathscrRMk_downPoly_two_mul_upPoly k p 2
        rw [heq]; refine sub_mem (Algebra.subset_adjoin (.inr (by simp))) ?_
        rw [downPoly_mul_upPoly_self, map_prod]
        exact prod_mem fun j _ => Algebra.subset_adjoin (.inl ⟨⟨2, j⟩, rfl⟩)
      · exact Algebra.subset_adjoin (.inr (by simp))
      · exact Algebra.subset_adjoin (.inr (by simp))
/-- In `mathscrR k p`, `genSetS2 k p` and `genSetS1 k p` generate the same `k`-subalgebra. -/
theorem lemma_adjoin_S2_eq_S1 (p : Fin 3 → ℕ) :
    Algebra.adjoin k (genSetS2 k p) = Algebra.adjoin k (genSetS1 k p) := by
  apply le_antisymm
  · refine Algebra.adjoin_mono ?_; rintro x (hx | hx)
    · exact .inl hx
    · rcases hx with rfl | rfl | rfl | rfl
      · exact .inr ⟨(0, 1), rfl⟩
      · exact .inr ⟨(0, 2), rfl⟩
      · exact .inr ⟨(1, 0), rfl⟩
      · exact .inr ⟨(1, 2), rfl⟩
  · refine Algebra.adjoin_le ?_; rintro x (⟨a, rfl⟩ | ⟨⟨i, l⟩, rfl⟩)
    · exact Algebra.subset_adjoin (.inl ⟨a, rfl⟩)
    · have hdiag (s : Fin 3) :
          mathscrRMk k p (downPoly k p s * upPoly k p s) ∈ Algebra.adjoin k (genSetS2 k p) := by
        rw [downPoly_mul_upPoly_self, map_prod]
        exact prod_mem fun j _ => Algebra.subset_adjoin (.inl ⟨⟨s, j⟩, rfl⟩)
      fin_cases i <;> fin_cases l <;> dsimp only
      · exact hdiag 0
      · exact Algebra.subset_adjoin (.inr (by simp))
      · exact Algebra.subset_adjoin (.inr (by simp))
      · exact Algebra.subset_adjoin (.inr (by simp))
      · exact hdiag 1
      · exact Algebra.subset_adjoin (.inr (by simp))
      · change mathscrRMk k p (downPoly k p 2 * upPoly k p 0) ∈ _
        rw [mathscrRMk_downPoly_two_mul_upPoly]
        exact sub_mem (Algebra.subset_adjoin (.inr (by simp))) (hdiag 0)
      · change mathscrRMk k p (downPoly k p 2 * upPoly k p 1) ∈ _
        rw [mathscrRMk_downPoly_two_mul_upPoly]
        exact sub_mem (hdiag 1) (Algebra.subset_adjoin (.inr (by simp)))
      · exact hdiag 2
/-- Over any commutative ring `k`, `mathscrRWeightZero k p hp` is generated by `genSetS3 k p`. -/
theorem mathscrRWeightZero_eq_adjoin_S3 (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    mathscrRWeightZero k p hp = Algebra.adjoin k (genSetS3 k p) := by
  rw [mathscrRWeightZero_eq_adjoin_S1, ← lemma_adjoin_S2_eq_S1, ← lemma_adjoin_S3_eq_S2]
end FiniteGenerators

section FiniteGeneratorsField
/-- Over an infinite field, `mathscrRG k p` is generated as a `k`-algebra by `genSetS1 k p`. -/
theorem prop_invariantRing_generated_by_S1 (k : Type u) [Field k] [Infinite k] (p : Fin 3 → ℕ)
    [Fact (∀ i, 0 < p i)] : mathscrRG k p = Algebra.adjoin k (genSetS1 k p) := by
  rw [mathscrRG_eq_mathscrRWeightZero, mathscrRWeightZero_eq_adjoin_S1]
/-- Over an infinite field, `mathscrRG k p` is generated as a `k`-algebra by `genSetS3 k p`. -/
theorem mathscrRG_eq_adjoin_S3 (k : Type u) [Field k] [Infinite k] (p : Fin 3 → ℕ)
    [Fact (∀ i, 0 < p i)] : mathscrRG k p = Algebra.adjoin k (genSetS3 k p) := by
  rw [mathscrRG_eq_mathscrRWeightZero, mathscrRWeightZero_eq_adjoin_S3]
end FiniteGeneratorsField

/-! ### Deformation Base Comorphism and Weight-Piece Base Change -/
section BaseComorphism
variable (k : Type u) [CommRing k]
/-- Differences of 2-cycles lie in the weight-zero subalgebra `mathscrRWeightZero k p hp`. -/
theorem twoCycle_sub_mem_weightZero {p : Fin 3 → ℕ} (hp : ∀ i, 0 < p i)
    (s₁ : Fin 3) (j₁ : Fin (p s₁)) (s₂ : Fin 3) (j₂ : Fin (p s₂)) :
    mathscrRMk k p (twoCycle k s₁ j₁ - twoCycle k s₂ j₂) ∈ mathscrRWeightZero k p hp :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    ((MvPolynomial.mem_weightedHomogeneousSubmodule k (arrowWeight p) 0 _).mpr
      ((twoCycle_isWeightedHomogeneous k s₁ j₁).sub (twoCycle_isWeightedHomogeneous k s₂ j₂)))
/-- Comorphism `π* : DeltaCoordRing k p →ₐ[k] mathscrRWeightZero k p hp` of the deformation family
projection `Spec R^G → Δ`. -/
noncomputable def piComorphism (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    DeltaCoordRing k p →ₐ[k] mathscrRWeightZero k p hp :=
  MvPolynomial.aeval fun
    | .arm s i =>
        ⟨mathscrRMk k p (twoCycle k s ⟨i.1, by omega⟩ - twoCycle k s ⟨i.1 + 1, by omega⟩),
          twoCycle_sub_mem_weightZero k hp s ⟨i.1, by omega⟩ s ⟨i.1 + 1, by omega⟩⟩
    | .a => ⟨mathscrRMk k p (twoCycle k 1 ⟨0, hp 1⟩ - twoCycle k 0 ⟨0, hp 0⟩),
        twoCycle_sub_mem_weightZero k hp 1 ⟨0, hp 1⟩ 0 ⟨0, hp 0⟩⟩
    | .b => ⟨mathscrRMk k p (twoCycle k 1 ⟨0, hp 1⟩ - twoCycle k 2 ⟨0, hp 2⟩),
        twoCycle_sub_mem_weightZero k hp 1 ⟨0, hp 1⟩ 2 ⟨0, hp 2⟩⟩
/-- Composition of `piComorphism` with the inclusion `mathscrRWeightZero k p hp →ₐ[k] mathscrR k p`.
-/
noncomputable def piToMathscrR (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    DeltaCoordRing k p →ₐ[k] mathscrR k p :=
  (mathscrRWeightZero k p hp).val.comp (piComorphism k p hp)
/-- Evaluation of `piToMathscrR` on interior arm coordinates. -/
@[simp] theorem piToMathscrR_X_arm (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (s : Fin 3)
    (i : Fin (p s - 1)) :
    piToMathscrR k p hp (MvPolynomial.X (.arm s i)) =
      mathscrRMk k p (twoCycle k s ⟨i.1, by omega⟩ - twoCycle k s ⟨i.1 + 1, by omega⟩) := by
  simp [piToMathscrR, piComorphism]
/-- Evaluation of `piToMathscrR` on the top coordinate `a`. -/
@[simp] theorem piToMathscrR_X_a (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    piToMathscrR k p hp (MvPolynomial.X .a) =
      mathscrRMk k p (twoCycle k 1 ⟨0, hp 1⟩ - twoCycle k 0 ⟨0, hp 0⟩) := by
  simp [piToMathscrR, piComorphism]
/-- Evaluation of `piToMathscrR` on the top coordinate `b`. -/
@[simp] theorem piToMathscrR_X_b (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    piToMathscrR k p hp (MvPolynomial.X .b) =
      mathscrRMk k p (twoCycle k 1 ⟨0, hp 1⟩ - twoCycle k 2 ⟨0, hp 2⟩) := by
  simp [piToMathscrR, piComorphism]
private theorem piToMathscrR_C (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (c : k) :
    piToMathscrR k p hp (MvPolynomial.C c) = mathscrRMk k p (MvPolynomial.C c) := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← AlgHom.commutes (mathscrRMk k p),
    MvPolynomial.algebraMap_eq]
private theorem piToMathscrR_sum_arm (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) (s : Fin 3) :
    piToMathscrR k p hp (∑ i : Fin (p s - 1), MvPolynomial.X (.arm s i)) =
      mathscrRMk k p (twoCycle k s ⟨0, hp s⟩ -
        twoCycle k s ⟨p s - 1, Nat.sub_lt (hp s) one_pos⟩) := by
  rw [map_sum]
  let f : ℕ → mathscrR k p := fun j =>
    if h : j < p s then mathscrRMk k p (twoCycle k s ⟨j, h⟩) else 0
  have hc : ∑ i : Fin (p s - 1), piToMathscrR k p hp (MvPolynomial.X (.arm s i)) =
      ∑ i : Fin (p s - 1), (f i.1 - f (i.1 + 1)) :=
    Finset.sum_congr rfl fun i _ => by
      simp [f, show i.1 < p s by omega, show i.1 + 1 < p s by omega]
  rw [hc, sum_fin_sub_aux (p s - 1) f, map_sub]; simp [f, hp s, Nat.sub_lt (hp s) one_pos]
/-- `piToMathscrR` sends the universal parameter `A` to `v_{1,p₁} - v_{2,p₂}`. -/
theorem piToMathscrR_universalA (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    piToMathscrR k p hp (deltaUniversalParams k p).A =
      mathscrRMk k p (twoCycle k 0 ⟨p 0 - 1, Nat.sub_lt (hp 0) one_pos⟩ -
        twoCycle k 1 ⟨p 1 - 1, Nat.sub_lt (hp 1) one_pos⟩) := by
  rw [deltaUniversalParams_A_eq]
  simp only [map_sub, piToMathscrR_sum_arm, piToMathscrR_X_a]; ring
/-- `piToMathscrR` sends the universal parameter `B` to `v_{3,p₃} - v_{2,p₂}`. -/
theorem piToMathscrR_universalB (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    piToMathscrR k p hp (deltaUniversalParams k p).B =
      mathscrRMk k p (twoCycle k 2 ⟨p 2 - 1, Nat.sub_lt (hp 2) one_pos⟩ -
        twoCycle k 1 ⟨p 1 - 1, Nat.sub_lt (hp 1) one_pos⟩) := by
  rw [deltaUniversalParams_B_eq]
  simp only [map_sub, piToMathscrR_sum_arm, piToMathscrR_X_b]; ring
/-- The kernel of `deltaEvalHom k γ` is generated by the linear coordinate differences `X v - γ_v`.
-/
theorem ker_deltaEvalHom_eq_span {p : Fin 3 → ℕ} (γ : DeformParams k p) :
    RingHom.ker (deltaEvalHom k γ).toRingHom =
      Ideal.span (Set.range fun v : DeltaFreeVar p =>
        MvPolynomial.X v - MvPolynomial.C (deltaEvalHom k γ (MvPolynomial.X v))) := by
  let I := Ideal.span (Set.range fun v : DeltaFreeVar p =>
    MvPolynomial.X v - MvPolynomial.C (deltaEvalHom k γ (MvPolynomial.X v)))
  apply le_antisymm
  · intro f hf
    have hsub : ∀ g : DeltaCoordRing k p, g - MvPolynomial.C (deltaEvalHom k γ g) ∈ I := by
      intro g; induction g using MvPolynomial.induction_on with
      | C a => rw [deltaEvalHom_C, sub_self]; exact I.zero_mem
      | add g₁ g₂ ih₁ ih₂ =>
        have : g₁ + g₂ - MvPolynomial.C (deltaEvalHom k γ (g₁ + g₂)) =
            (g₁ - MvPolynomial.C (deltaEvalHom k γ g₁)) +
            (g₂ - MvPolynomial.C (deltaEvalHom k γ g₂)) := by simp [map_add]; ring
        exact this ▸ I.add_mem ih₁ ih₂
      | mul_X g v ih =>
        have : g * MvPolynomial.X v - MvPolynomial.C (deltaEvalHom k γ (g * MvPolynomial.X v)) =
            g * (MvPolynomial.X v - MvPolynomial.C (deltaEvalHom k γ (MvPolynomial.X v))) +
            MvPolynomial.C (deltaEvalHom k γ (MvPolynomial.X v)) *
              (g - MvPolynomial.C (deltaEvalHom k γ g)) := by simp [map_mul]; ring
        exact this ▸ I.add_mem (I.mul_mem_left g (Ideal.subset_span ⟨v, rfl⟩)) (I.mul_mem_left _ ih)
    have h0 : deltaEvalHom k γ f = 0 := hf
    simpa [h0] using hsub f
  · refine Ideal.span_le.mpr ?_; rintro _ ⟨v, rfl⟩
    change deltaEvalHom k γ (MvPolynomial.X v - MvPolynomial.C (deltaEvalHom k γ _)) = 0
    rw [map_sub, deltaEvalHom_C, sub_self]
/-- For `γ ∈ Δ`, pushing forward `ker (deltaEvalHom k γ)` along `piToMathscrR` yields exactly
`deformedRepIdeal k p hp γ`. -/
theorem map_ker_deltaEvalHom_eq_deformedRepIdeal (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) :
    Ideal.map (piToMathscrR k p hp).toRingHom (RingHom.ker (deltaEvalHom k γ).toRingHom) =
      deformedRepIdeal k p hp γ := by
  have hmem {g : DeltaCoordRing k p} {r : repCoordRing k p} (hg : deltaEvalHom k γ g = 0)
      (heq : piToMathscrR k p hp g = mathscrRMk k p r) :
      mathscrRMk k p r ∈ Ideal.map (piToMathscrR k p hp).toRingHom
        (RingHom.ker (deltaEvalHom k γ).toRingHom) := heq ▸ Ideal.mem_map_of_mem _ hg
  apply le_antisymm
  · rw [ker_deltaEvalHom_eq_span, Ideal.map_span]; refine Ideal.span_le.mpr ?_
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    cases v with
    | arm s i =>
      have h : piToMathscrR k p hp (MvPolynomial.X (.arm s i) -
          MvPolynomial.C (deltaEvalHom k γ (MvPolynomial.X (.arm s i)))) =
          mathscrRMk k p (deformedArmPoly k γ s i) := by
        rw [deformedArmPoly_eq, deltaEvalHom_X_arm, map_sub, piToMathscrR_X_arm, piToMathscrR_C,
          ← map_sub]
      exact h ▸ Ideal.subset_span ⟨_, .inl ⟨⟨s, i⟩, rfl⟩, rfl⟩
    | a =>
      have h : piToMathscrR k p hp (MvPolynomial.X .a -
          MvPolynomial.C (deltaEvalHom k γ (MvPolynomial.X .a))) =
          mathscrRMk k p (twoCycle k 1 ⟨0, hp 1⟩ - twoCycle k 0 ⟨0, hp 0⟩ -
            MvPolynomial.C γ.a) := by
        rw [deltaEvalHom_X_a, map_sub, piToMathscrR_X_a, piToMathscrR_C, ← map_sub]
      exact h ▸ Ideal.subset_span ⟨_, .inr (.inl rfl), rfl⟩
    | b =>
      have h : piToMathscrR k p hp (MvPolynomial.X .b -
          MvPolynomial.C (deltaEvalHom k γ (MvPolynomial.X .b))) =
          mathscrRMk k p (twoCycle k 1 ⟨0, hp 1⟩ - twoCycle k 2 ⟨0, hp 2⟩ -
            MvPolynomial.C γ.b) := by
        rw [deltaEvalHom_X_b, map_sub, piToMathscrR_X_b, piToMathscrR_C, ← map_sub]
      exact h ▸ Ideal.subset_span ⟨_, .inr (.inr (.inl rfl)), rfl⟩
  · refine Ideal.span_le.mpr ?_; rintro _ ⟨_, hf, rfl⟩
    rcases hf with ⟨⟨s, i⟩, rfl⟩ | rfl | rfl | rfl | rfl
    · exact hmem (g := MvPolynomial.X (.arm s i) - MvPolynomial.C (γ.arm s i))
        (by rw [map_sub, deltaEvalHom_X_arm, deltaEvalHom_C, sub_self])
        (by dsimp only; rw [deformedArmPoly_eq, map_sub, piToMathscrR_X_arm, piToMathscrR_C,
          ← map_sub])
    · exact hmem (g := MvPolynomial.X .a - MvPolynomial.C γ.a)
        (by rw [map_sub, deltaEvalHom_X_a, deltaEvalHom_C, sub_self])
        (by rw [map_sub, piToMathscrR_X_a, piToMathscrR_C, ← map_sub])
    · exact hmem (g := MvPolynomial.X .b - MvPolynomial.C γ.b)
        (by rw [map_sub, deltaEvalHom_X_b, deltaEvalHom_C, sub_self])
        (by rw [map_sub, piToMathscrR_X_b, piToMathscrR_C, ← map_sub])
    · exact hmem (g := (deltaUniversalParams k p).A - MvPolynomial.C γ.A)
        (by rw [map_sub, deltaEvalHom_A hγ, deltaEvalHom_C, sub_self])
        (by rw [map_sub, piToMathscrR_universalA, piToMathscrR_C, ← map_sub])
    · exact hmem (g := (deltaUniversalParams k p).B - MvPolynomial.C γ.B)
        (by rw [map_sub, deltaEvalHom_B hγ, deltaEvalHom_C, sub_self])
        (by rw [map_sub, piToMathscrR_universalB, piToMathscrR_C, ← map_sub])
/-- Local `DeltaCoordRing k p`-algebra structure on `mathscrR k p` induced by `piToMathscrR`. -/
@[instance_reducible]
noncomputable def mathscrRDeltaAlgebra (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i) :
    Algebra (DeltaCoordRing k p) (mathscrR k p) :=
  (piToMathscrR k p hp).toRingHom.toAlgebra
/-- The weight-`w` graded piece `mathscrRGrading k p w` viewed as a `DeltaCoordRing k p`-submodule
of `mathscrR k p` via `piToMathscrR`. -/
noncomputable def mathscrRGradingDeltaSubmodule (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (w : WeightMap p) :
    @Submodule (DeltaCoordRing k p) (mathscrR k p) _ _ (mathscrRDeltaAlgebra k p hp).toModule :=
  let _ := mathscrRDeltaAlgebra k p hp
  { carrier := mathscrRGrading k p w
    add_mem' := Submodule.add_mem _
    zero_mem' := Submodule.zero_mem _
    smul_mem' := fun r x hx => by
      let _ := MvPolynomial.WeightedHomogeneousSubmodule.gradedMonoid (R := k) (w := arrowWeight p)
      have h0 : piToMathscrR k p hp r ∈ mathscrRGrading k p 0 := (piComorphism k p hp r).2
      change piToMathscrR k p hp r * x ∈ mathscrRGrading k p w; rw [← zero_add w]
      exact TauCeti.GradedAlgebra.mul_mem_quotientPiece _ _ h0 hx }
/-- Membership in `mathscrRGradingDeltaSubmodule` coincides with membership in `mathscrRGrading`. -/
@[simp] theorem mem_mathscrRGradingDeltaSubmodule_iff (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    (w : WeightMap p) (x : mathscrR k p) :
    x ∈ mathscrRGradingDeltaSubmodule k p hp w ↔ x ∈ mathscrRGrading k p w := Iff.rfl
/-- Exact weight-`w` fiber base change: for `γ ∈ Δ` and every weight `w : WeightMap p`, an element
lies in `mathscrRGrading k p w ∩ deformedRepIdeal k p hp γ` if and only if it lies in the
`DeltaCoordRing k p`-submodule `(ker (deltaEvalHom k γ)) • mathscrRGrading k p w`. -/
theorem mem_mathscrRGrading_and_deformedRepIdeal_iff (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) (w : WeightMap p) (x : mathscrR k p) :
    let _ := mathscrRDeltaAlgebra k p hp
    (x ∈ mathscrRGrading k p w ∧ x ∈ deformedRepIdeal k p hp γ) ↔
      x ∈ (RingHom.ker (deltaEvalHom k γ).toRingHom) •
        mathscrRGradingDeltaSubmodule k p hp w := by
  let _ := mathscrRDeltaAlgebra k p hp; let _ := gradedAlgebraMathscrR k p hp
  let K := RingHom.ker (deltaEvalHom k γ).toRingHom
  let M := mathscrRGradingDeltaSubmodule k p hp w
  constructor
  · rintro ⟨hxw, hxi⟩
    rw [← map_ker_deltaEvalHom_eq_deformedRepIdeal k p hp hγ] at hxi
    have hproj : ∀ z ∈ Ideal.map (piToMathscrR k p hp).toRingHom K,
        ∀ a : mathscrR k p, GradedRing.proj (mathscrRGrading k p) w (a * z) ∈ K • M := by
      intro z hz; rw [Ideal.map] at hz; refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨r, hr, rfl⟩ a
        have hr0 : piToMathscrR k p hp r ∈ mathscrRGrading k p 0 := (piComorphism k p hp r).2
        have hmul := DirectSum.coe_decompose_mul_of_right_mem_zero (mathscrRGrading k p) hr0
          (a := a) (i := w)
        have hproj_eq : GradedRing.proj (mathscrRGrading k p) w (a * piToMathscrR k p hp r) =
            r • GradedRing.proj (mathscrRGrading k p) w a := by
          rw [GradedRing.proj_apply, hmul, mul_comm]; rfl
        change GradedRing.proj (mathscrRGrading k p) w (a * piToMathscrR k p hp r) ∈ K • M
        rw [hproj_eq]
        exact Submodule.smul_mem_smul hr (DirectSum.decompose (mathscrRGrading k p) a w).2
      · intro a; simp
      · intro z₁ z₂ _ _ ih₁ ih₂ a; rw [mul_add, map_add]; exact add_mem (ih₁ a) (ih₂ a)
      · intro b z _ ih a
        change GradedRing.proj (mathscrRGrading k p) w (a * (b * z)) ∈ K • M
        rw [← mul_assoc]; exact ih (a * b)
    have hx_proj : GradedRing.proj (mathscrRGrading k p) w (1 * x) = x := by
      rw [one_mul, GradedRing.proj_apply, DirectSum.decompose_of_mem_same (mathscrRGrading k p) hxw]
    exact hx_proj ▸ hproj x hxi 1
  · intro hx; refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr y hy
      have hy' : y ∈ mathscrRGrading k p w :=
        (mem_mathscrRGradingDeltaSubmodule_iff k p hp w y).mp hy
      have hr_mem : piToMathscrR k p hp r ∈ deformedRepIdeal k p hp γ := by
        rw [← map_ker_deltaEvalHom_eq_deformedRepIdeal k p hp hγ]; exact Ideal.mem_map_of_mem _ hr
      refine ⟨?_, (deformedRepIdeal k p hp γ).mul_mem_right y hr_mem⟩
      change piToMathscrR k p hp r * y ∈ mathscrRGrading k p w
      have hr0 : piToMathscrR k p hp r ∈ mathscrRGrading k p 0 := (piComorphism k p hp r).2
      simpa [zero_add] using SetLike.GradedMul.mul_mem hr0 hy'
    · intro _ _ h₁ h₂
      exact ⟨Submodule.add_mem _ h₁.1 h₂.1, (deformedRepIdeal k p hp γ).add_mem h₁.2 h₂.2⟩
/-- For `γ ∈ Δ`, the weight-zero subalgebra of `deformedRepCoordRing k p hp γ` is canonically
isomorphic to the fiber quotient of `mathscrRWeightZero k p hp` above `γ`. -/
noncomputable def deformedRepWeightZero_algEquiv_quotient (p : Fin 3 → ℕ) (hp : ∀ i, 0 < p i)
    {γ : DeformParams k p} (hγ : γ ∈ deltaSubspace k p) :
    deformedRepWeightZero k p hp γ ≃ₐ[k]
      (mathscrRWeightZero k p hp ⧸
        Ideal.map (piComorphism k p hp).toRingHom (RingHom.ker (deltaEvalHom k γ).toRingHom)) := by
  let I₀ := Ideal.map (piComorphism k p hp).toRingHom (RingHom.ker (deltaEvalHom k γ).toRingHom)
  let φ : mathscrRWeightZero k p hp →ₐ[k] deformedRepWeightZero k p hp γ :=
    { toFun := fun x => ⟨Ideal.Quotient.mk (deformedRepIdeal k p hp γ) x.1,
        TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ x.2⟩
      map_one' := Subtype.ext rfl, map_mul' := fun _ _ => Subtype.ext rfl,
      map_zero' := Subtype.ext rfl, map_add' := fun _ _ => Subtype.ext rfl,
      commutes' := fun _ => Subtype.ext rfl }
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hz
    exact ⟨⟨y, hy⟩, Subtype.ext rfl⟩
  have hker : RingHom.ker φ.toRingHom = I₀ := by
    let _ := mathscrRDeltaAlgebra k p hp
    ext x; rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subtype.ext_iff]
    change Ideal.Quotient.mk (deformedRepIdeal k p hp γ) x.1 = 0 ↔ x ∈ I₀
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hmem
      have hsmul := (mem_mathscrRGrading_and_deformedRepIdeal_iff k p hp hγ 0 x.1).mp ⟨x.2, hmem⟩
      have hin : ∀ z ∈ (RingHom.ker (deltaEvalHom k γ).toRingHom) •
          mathscrRGradingDeltaSubmodule k p hp 0, ∃ u ∈ I₀, u.1 = z := fun z hz =>
        Submodule.smul_induction_on hz
          (fun r hr y hy =>
            let hy' : y ∈ mathscrRWeightZero k p hp :=
              (mem_mathscrRGradingDeltaSubmodule_iff k p hp 0 y).mp hy
            ⟨piComorphism k p hp r * ⟨y, hy'⟩,
              I₀.mul_mem_right ⟨y, hy'⟩ (Ideal.mem_map_of_mem _ hr), rfl⟩)
          (by rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩; exact ⟨u₁ + u₂, I₀.add_mem hu₁ hu₂, rfl⟩)
      obtain ⟨u, hu, hux⟩ := hin x.1 hsmul; exact Subtype.ext hux ▸ hu
    · intro hx
      have hmap : Ideal.map (mathscrRWeightZero k p hp).val.toRingHom I₀ =
          deformedRepIdeal k p hp γ := by
        rw [Ideal.map_map]; exact map_ker_deltaEvalHom_eq_deformedRepIdeal k p hp hγ
      exact hmap ▸ Ideal.mem_map_of_mem _ hx
  exact (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.trans
    (Ideal.quotientEquivAlgOfEq k hker)
end BaseComorphism

end Papers.arxiv_2309_02982
