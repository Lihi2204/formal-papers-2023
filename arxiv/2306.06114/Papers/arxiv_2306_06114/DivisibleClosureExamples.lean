module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatolij Dvurečenskij, Omid Zahiri,
   "Representation and Embedding of Pseudo MV-algebras with Square Roots II. Closures",
   arXiv:2306.06114, https://arxiv.org/abs/2306.06114. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.LocallyConstant.Algebra
public import Papers.arxiv_2306_06114.RDGEmbedding
public import Papers.arxiv_2306_06114.RDGExamples
public import Papers.arxiv_2306_06114.SquareRootClosure
public import Papers.arxiv_2306_06114.StrictClosure
public import Papers.arxiv_2306_06114.StrictIdeals

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Int.GCD

/-!
# Examples of Square Root Closures and Strict Square Root Closures

Formalization of `main.tex` (`arXiv:2306.06114`, lines 1033–1069)
under standard Lean axioms: rational subgroups `pPowerRat`, `intOverRat`, `dyadicOverRat`, and
Example `\label{ex:D(M)}` parts (1)–(9). Part (5) formalizes the valid strict closure half
$\mathbf{C}(M)$ (see `Papers.arxiv_2306_06114.ChangCounterexample` for $\mathbf{D}(M)$).
-/

public section

open PseudoMVAlgebra UnitIntervalPseudoMV
open scoped Cardinal

universe u v
namespace Papers.arxiv_2306_06114

-- ## Closure Bridges

private def pmvComp {A B C : Type*} {iA : PseudoMVAlgebra A} {iB : PseudoMVAlgebra B}
    {iC : PseudoMVAlgebra C} (ψ : @PseudoMVHom B C iB iC) (φ : @PseudoMVHom A B iA iB) :=
  @PseudoMVHom.comp _ _ iA iB _ iC ψ φ
private def pmvTrans {A B C : Type*} {iA : PseudoMVAlgebra A} {iB : PseudoMVAlgebra B}
    {iC : PseudoMVAlgebra C} (e₁ : @PseudoMVEquiv A B iA iB) (e₂ : @PseudoMVEquiv B C iB iC) :=
  @PseudoMVEquiv.trans _ _ iA iB _ iC e₁ e₂
private def pmvSymm {A B : Type*} {iA : PseudoMVAlgebra A} {iB : PseudoMVAlgebra B}
    (e : @PseudoMVEquiv A B iA iB) := @PseudoMVEquiv.symm _ _ iA iB e
private def idPseudoMVEquiv {P : Type*} (i₁ i₂ : PseudoMVAlgebra P)
    (ha : ∀ x y : P, @Add.add P i₁.toAdd x y = @Add.add P i₂.toAdd x y)
    (hL : ∀ x, @pNegL P i₁ x = @pNegL P i₂ x) (hR : ∀ x, @pNegR P i₁ x = @pNegR P i₂ x) :
    @PseudoMVEquiv P P i₁ i₂ :=
  @PseudoMVEquiv.mk P P i₁ i₂ (@AddEquiv.mk P P i₁.toAdd i₂.toAdd (Equiv.refl P) ha) hL hR
private def unitIntervalPMVToMVEquiv (G : Type*) [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (u : G) [Fact (0 ≤ u)] :
    @PseudoMVEquiv (UnitIntervalPseudoMV G u) (UnitIntervalPseudoMV G u)
      instPseudoMVAlgebraFact (MVAlgebra.toPseudoMVAlgebra _) :=
  idPseudoMVEquiv _ _
    (fun x y ↦ ext (by change (x + y).val = (MVAlgebra.mvAdd x y).val; rw [val_add, val_mvAdd]))
    (fun _ ↦ ext (by rw [val_pNegL, MVAlgebra.pNegL_toPseudoMVAlgebra, val_mvNeg]))
    (fun _ ↦ ext (by rw [val_pNegR, MVAlgebra.pNegR_toPseudoMVAlgebra, val_mvNeg]; abel))
private theorem isStrictSquareRoot_unitInterval_mv {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (u : G) [Fact (0 ≤ u)] {r}
    (hr : @IsStrictSquareRoot (UnitIntervalPseudoMV G u) instPseudoMVAlgebraFact r) :
    @IsStrictSquareRoot (UnitIntervalPseudoMV G u)
      (@MVAlgebra.toPseudoMVAlgebra _ instMVAlgebra) r := by
  let iP := @MVAlgebra.toPseudoMVAlgebra (UnitIntervalPseudoMV G u) instMVAlgebra
  let s := @PseudoMVEquiv.conjSquareRoot _ _ instPseudoMVAlgebraFact iP
    (unitIntervalPMVToMVEquiv G u) (@IsSquareRoot.toSquareRoot _ instPseudoMVAlgebraFact _ hr.1)
  have hs : @DFunLike.coe (@SquareRoot _ iP) _ _ (@SquareRoot.instFunLike _ iP) s = r := by
    rw [@PseudoMVEquiv.conjSquareRoot_def _ _ instPseudoMVAlgebraFact iP]; rfl
  refine ⟨hs ▸ @SquareRoot.isSquareRoot _ iP s, ext ?_⟩
  change (r 0).val = (MVAlgebra.mvNeg (r 0)).val; rw [val_mvNeg, ← val_pNegL]
  exact congrArg val (@IsStrictSquareRoot.apply_zero_eq_pNegL _ instPseudoMVAlgebraFact _ hr)
private noncomputable def mvStrictClosureEquiv (M : Type u) [MVAlgebra M] :
    @PseudoMVEquiv (mvStrictSquareRootClosure M) (mvStrictSquareRootClosure M)
      (instPseudoMVAlgebraMVStrictSquareRootClosure M)
      (@MVAlgebra.toPseudoMVAlgebra _ (instMVAlgebraMVStrictSquareRootClosure M)) :=
  let _ := MVAlgebra.toPseudoMVAlgebra M; let _ := mvUniversalAddCommGroup M
  let _ := mvUniversalIsOrderedAddMonoid M; unitIntervalPMVToMVEquiv _ _

section UnitIntervalMVHom
variable {G H : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] [AddCommGroup H]
  [Lattice H] [IsOrderedAddMonoid H] {u : G} {v : H} [Fact (0 ≤ u)] [Fact (0 ≤ v)]
/-- Bundled `MVHom` version of `UnitIntervalPseudoMV.mapHom` for abelian unital $\ell$-groups. -/
@[expose] def unitIntervalMapMVHom (ι : UnitalLatticeAddMonoidHom G H u v) :
    MVHom (UnitIntervalPseudoMV G u) (UnitIntervalPseudoMV H v) where
  toFun := mapHom ι; map_mvZero' := ext (map_zero ι)
  map_mvNeg' _ := ext (by simp [val_mvNeg, ι.map_unit])
  map_mvAdd' _ _ := ext (by simp [val_mvAdd, ι.map_unit])
/-- Definitional formula for `unitIntervalMapMVHom ι`. -/
lemma unitIntervalMapMVHom_def (ι : UnitalLatticeAddMonoidHom G H u v) :
    ⇑(unitIntervalMapMVHom ι) = ⇑(mapHom ι) := rfl
/-- Underlying group value of `unitIntervalMapMVHom ι x`. -/
@[simp, grind =] lemma val_unitIntervalMapMVHom (ι : UnitalLatticeAddMonoidHom G H u v)
    (x : UnitIntervalPseudoMV G u) : (unitIntervalMapMVHom ι x).val = ι x.val := rfl
end UnitIntervalMVHom

private theorem strictClosure_of_pow_two_bridge {M G H : Type u} [MVAlgebra M]
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] [AddCommGroup H] [Lattice H]
    [IsOrderedAddMonoid H] {u : G} {v : H} [Fact (0 ≤ u)] [Fact (0 ≤ v)]
    (eM : MVEquiv M (UnitIntervalPseudoMV G u)) (hu : Order.IsStrongOrderUnit u)
    (hv : Order.IsStrongOrderUnit v) (ι : UnitalLatticeAddMonoidHom G H u v)
    (hinj : Function.Injective ι) (hdiv : IsTwoDivisible H)
    (hex : ∀ h : H, ∃ (k : ℕ) (g : G), (2 ^ k) • h = ι g) :
    let D := UnitIntervalPseudoMV H v
    let s : D → D := divSquareRoot hdiv (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)
    IsStrictSquareRoot s ∧ IsStrictSquareRootClosure s (mapHom ι) ∧
      @IsStrictSquareRootClosure M D (MVAlgebra.toPseudoMVAlgebra M)
        (MVAlgebra.toPseudoMVAlgebra D) s
        ((unitIntervalMapMVHom ι).comp eM.toMVHom).toPseudoMVHom ∧
      Nonempty (MVEquiv (mvStrictSquareRootClosure M) D) ∧
      ((@booleanPrimeNormalIdeals M (MVAlgebra.toPseudoMVAlgebra M) = ∅) →
        IsSquareRootClosure s ((unitIntervalMapMVHom ι).comp eM.toMVHom)) ∧
      (¬ HasSquareRoot (UnitIntervalPseudoMV G u) → ¬ Function.Surjective (mapHom ι)) := by
  intro D s
  let iM := MVAlgebra.toPseudoMVAlgebra M; let iC := instPseudoMVAlgebraMVStrictSquareRootClosure M
  have hs : @IsStrictSquareRoot D instPseudoMVAlgebraFact s :=
    isStrictSquareRoot_divSquareRoot hdiv (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)
  have hcl := (isStrictSquareRootClosure_iff_forall_exists_pow_two_nsmul hu hv ι hinj hs).mpr hex
  have hns : ¬ HasSquareRoot (UnitIntervalPseudoMV G u) → ¬ Function.Surjective (mapHom ι) :=
    fun hno hsurj ↦ hno <| (PseudoMVEquiv.hasSquareRoot_iff (PseudoMVEquiv.ofBijective
      (mapHom ι) ⟨(mapHom_injective_iff hu _).mpr hinj, hsurj⟩)).mpr ⟨s, hs.isSquareRoot⟩
  let ePMV := pmvTrans (MVEquiv.equivPseudoMVEquiv eM) (pmvSymm (unitIntervalPMVToMVEquiv G u))
  have hcl' := @IsStrictSquareRootClosure.of_equiv_left M _ D iM instPseudoMVAlgebraFact
    instPseudoMVAlgebraFact s ePMV (mapHom ι) hcl
  have hmsc := isStrictSquareRootClosure_mvStrictSquareRootClosure M
  let e1 := @IsStrictSquareRootClosure.equiv M _ D iM iC instPseudoMVAlgebraFact _ _ _ _
    hmsc hcl'
  have hsc := isStrictSquareRoot_unitInterval_mv v hs
  let iD := @MVAlgebra.toPseudoMVAlgebra D (@instMVAlgebra H _ _ _ v _)
  let _ := instMVAlgebraMVStrictSquareRootClosure M; let _ := @instMVAlgebra H _ _ _ v _
  let eMV : MVEquiv (mvStrictSquareRootClosure M) D := MVEquiv.equivPseudoMVEquiv.symm
    (pmvTrans (pmvSymm (mvStrictClosureEquiv M)) (pmvTrans e1 (unitIntervalPMVToMVEquiv H v)))
  have hcomp : eMV.toMVHom.comp (mvStrictSquareRootClosureMVHom M) =
      (unitIntervalMapMVHom ι).comp eM.toMVHom := MVHom.ext fun x ↦ by
    change eMV (mvStrictSquareRootClosureMVHom M x) = mapHom ι (eM x)
    rw [mvStrictSquareRootClosureMVHom_apply]
    exact @IsStrictSquareRootClosure.equiv_apply_comp M _ D iM iC instPseudoMVAlgebraFact
      _ _ _ _ hmsc hcl' x
  exact ⟨hs, hcl, (@PseudoMVHom.ext _ _ iM iD _ _ fun _ ↦ rfl : pmvComp
      (@PseudoMVEquiv.toPseudoMVHom _ _ instPseudoMVAlgebraFact iD (unitIntervalPMVToMVEquiv H v))
      (pmvComp (mapHom ι) (@PseudoMVEquiv.toPseudoMVHom _ _ iM instPseudoMVAlgebraFact ePMV)) =
      ((unitIntervalMapMVHom ι).comp eM.toMVHom).toPseudoMVHom) ▸
    @IsStrictSquareRootClosure.of_equiv_right M _ D iM instPseudoMVAlgebraFact iD s _ s hcl'
      (unitIntervalPMVToMVEquiv H v) hsc, ⟨eMV⟩,
    fun hE ↦ hcomp ▸ (isSquareRootClosure_of_booleanPrimeNormalIdeals_eq_empty hE).of_equiv_right
      eMV (@IsStrictSquareRoot.isSquareRoot _ iD _ hsc), hns⟩
private theorem not_mvEquiv_unitInterval_of_not_hasSquareRoot {G H : Type*} [AddCommGroup G]
    [Lattice G] [IsOrderedAddMonoid G] [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H]
    {u : G} {v : H} [Fact (0 ≤ u)] [Fact (0 ≤ v)] (hno : ¬ HasSquareRoot (UnitIntervalPseudoMV G u))
    {s : UnitIntervalPseudoMV H v → UnitIntervalPseudoMV H v} (hs : IsSquareRoot s) :
    ¬ Nonempty (MVEquiv (UnitIntervalPseudoMV G u) (UnitIntervalPseudoMV H v)) := fun ⟨e⟩ ↦
  hno ((PseudoMVEquiv.hasSquareRoot_iff (pmvTrans (unitIntervalPMVToMVEquiv G u) (pmvTrans
    (MVEquiv.equivPseudoMVEquiv e) (pmvSymm (unitIntervalPMVToMVEquiv H v))))).mpr ⟨s, hs⟩)
private theorem not_mvEquiv_unitInterval_of_isBoolean {M H : Type*} [MVAlgebra M] [Nontrivial M]
    [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H] {v : H} [Fact (0 ≤ v)]
    (hbool : @IsBooleanPseudoMV M (MVAlgebra.toPseudoMVAlgebra M))
    {s : UnitIntervalPseudoMV H v → UnitIntervalPseudoMV H v} (hs : IsStrictSquareRoot s) :
    ¬ Nonempty (@MVEquiv M (UnitIntervalPseudoMV H v) _ UnitIntervalPseudoMV.instMVAlgebra) :=
  fun ⟨e⟩ ↦ @not_nonempty_pseudoMVEquiv_of_isBoolean_of_isStrictSquareRoot M
    (UnitIntervalPseudoMV H v) _ instPseudoMVAlgebraFact _ hbool s hs
    ⟨pmvTrans (MVEquiv.equivPseudoMVEquiv e) (pmvSymm (unitIntervalPMVToMVEquiv H v))⟩
private theorem exists_strictSquareRoot_of_chain_hasSquareRoot {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)]
    (hx0 : ∃ x : UnitIntervalPseudoMV G u, 0 < x.val ∧ x.val < u)
    (hhas : HasSquareRoot (UnitIntervalPseudoMV G u)) :
    ∃ r : UnitIntervalPseudoMV G u → UnitIntervalPseudoMV G u, IsStrictSquareRoot r := by
  obtain ⟨x0, hx0p, hx0l⟩ := hx0; obtain ⟨r, hr⟩ := hhas
  have hc : IsPseudoMVChain (UnitIntervalPseudoMV G u) :=
    isPseudoMVChain_iff_nontrivial_and_le_total.mpr
      ⟨⟨⟨0, x0, fun h ↦ hx0p.ne' (congrArg val h).symm⟩⟩, fun x y ↦ le_total x.val y.val⟩
  refine (hc.eq_zero_or_eq_one_of_isBooleanElement
    hr.isBooleanElement_booleanSquareRootPart).elim
    (fun hb ↦ ⟨r, hr.isStrictSquareRoot_iff_booleanSquareRootPart_eq_zero.mpr hb⟩) fun hb ↦ ?_
  have h20 := two_nsmul_val_apply_zero_eq_sub_booleanSquareRootPart hr
  rw [hb, val_one, sub_self, two_nsmul] at h20
  have hr0 : r 0 = 0 :=
    ext ((add_eq_zero_iff_of_nonneg (r 0).val_nonneg (r 0).val_nonneg).mp h20).1
  exact (hc.eq_zero_or_eq_one_of_isBooleanElement
    ((hr.apply_zero_eq_zero_iff_forall_isBooleanElement.mp hr0) x0)).elim
    (fun h0 ↦ absurd (congrArg val h0) hx0p.ne') (fun h1 ↦ absurd (congrArg val h1) hx0l.ne)
private theorem booleanPrimeNormalIdeals_eq_empty_of_archimedean {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] [Archimedean G] {u : G} [Fact (0 ≤ u)]
    (hx0 : ∃ x : UnitIntervalPseudoMV G u, 0 < x.val ∧ x.val < u) :
    @booleanPrimeNormalIdeals (UnitIntervalPseudoMV G u) (MVAlgebra.toPseudoMVAlgebra _) = ∅ := by
  let M := UnitIntervalPseudoMV G u; let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M
  obtain ⟨x, hx_pos, hx_lt⟩ := hx0; refine Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦ ?_
  have _ : P.IsNormalClass := ⟨hP.2.1⟩
  have hpow (y : M) (hy : 0 < y.val) (hyP : y ∈ P) : (1 : M) ∈ P := by
    obtain ⟨n, hn⟩ := Archimedean.arch u hy
    have hval (k : ℕ) : k • y ∈ P ∧ (k • y).val = (k • y.val) ⊓ u :=
      Nat.rec ⟨zero_mem P, by simp [inf_eq_left.mpr (Fact.out : 0 ≤ u)]⟩ (fun k ih ↦
        ⟨succ_nsmul y k ▸ P.add_mem ih.1 hyP, by
          rw [succ_nsmul]; change (MVAlgebra.mvAdd (k • y) y).val = _
          rw [val_mvAdd, ih.2, inf_add, succ_nsmul, inf_assoc,
            inf_eq_right.mpr (le_add_of_nonneg_right y.val_nonneg)]⟩) k
    exact (ext ((hval n).2.trans ((inf_eq_right.mpr hn).trans val_mvOne.symm)) : n • y = 1) ▸
      (hval n).1
  exact hP.1.ne_top <| P.eq_top_iff_one_mem.mpr <|
    ((mem_booleanPrimeNormalIdeals_iff_quotient_two_elements hP.1).mp hP (P.quotientMk x)).elim
      (fun h0 ↦ hpow x hx_pos (P.quotientMk_eq_zero_iff.mp h0))
      (fun h1 ↦ hpow (pNegL x)
        (by rw [MVAlgebra.pNegL_toPseudoMVAlgebra, val_mvNeg]; exact sub_pos.mpr hx_lt)
        (P.quotientMk_eq_zero_iff.mp (by rw [P.quotientMk_pNegL, h1, pNegL_one_eq_zero])))
private theorem isStrongOrderUnit_sub_one {K : Type*} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] [Archimedean K] (G : AddSubgroup K) (u : G) (hu : u.1 = 1) :
    Order.IsStrongOrderUnit u :=
  Order.isStrongOrderUnit_iff_nonneg.mpr ⟨Subtype.coe_le_coe.mp (by simp [hu]), fun g _ ↦
    let ⟨k, hk⟩ := Archimedean.arch g.1 (by norm_num : (0 : K) < 1)
    ⟨k, Subtype.coe_le_coe.mp (by simpa [nsmul_eq_mul, hu] using hk)⟩⟩
private lemma subArchimedean {K : Type*} [AddCommGroup K] [PartialOrder K]
    [Archimedean K] (G : AddSubgroup K) : Archimedean G := ⟨fun x _ hy ↦ Archimedean.arch x.1 hy⟩
private lemma pow_two_add_nsmul_eq {d : ℚ} {k b : ℕ} {m : ℤ}
    (h : (2 ^ k) • d = (m : ℚ)) : (2 ^ (k + b)) • d = ((2 ^ b * m : ℤ) : ℚ) := by
  rw [nsmul_eq_mul, pow_add, Nat.cast_mul, mul_right_comm, ← nsmul_eq_mul, h]; push_cast; ring

-- ## Rational Subgroups

/-- Subgroup $\mathbb{D}(p) = \{j / p^m \mid j \in \mathbb{Z}, m \ge 0\}$ of $\mathbb{Q}$. -/
@[expose] def pPowerRat (p : ℕ) : AddSubgroup ℚ where
  carrier := {q : ℚ | ∃ (j : ℤ) (m : ℕ), q = (j : ℚ) / (p : ℚ) ^ m}; zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by rintro _ ⟨j, m, rfl⟩; exact ⟨-j, m, by push_cast; ring⟩
  add_mem' := by
    rintro _ _ ⟨j₁, m₁, rfl⟩ ⟨j₂, m₂, rfl⟩; by_cases hp : p = 0
    · subst hp; rcases m₁ with _ | _ <;> rcases m₂ with _ | _
      exacts [⟨j₁ + j₂, 0, by simp⟩, ⟨j₁, 0, by simp⟩, ⟨j₂, 0, by simp⟩, ⟨0, 1, by simp⟩]
    · have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
      exact ⟨j₁ * (p : ℤ) ^ m₂ + j₂ * (p : ℤ) ^ m₁, m₁ + m₂, by push_cast; rw [pow_add]; field_simp⟩
/-- Membership characterization for `pPowerRat p`. -/
@[simp, grind =] theorem mem_pPowerRat (p : ℕ) {q : ℚ} :
    q ∈ pPowerRat p ↔ ∃ (j : ℤ) (m : ℕ), q = (j : ℚ) / (p : ℚ) ^ m := Iff.rfl
/-- `1` belongs to `pPowerRat p`. -/
theorem one_mem_pPowerRat (p : ℕ) : (1 : ℚ) ∈ pPowerRat p := ⟨1, 0, by simp⟩
/-- `pPowerRat p` is $p$-divisible for `p ≠ 0`. -/
theorem forall_p_nsmul_eq_pPowerRat {p : ℕ} (hp : p ≠ 0) :
    ∀ q ∈ pPowerRat p, ∃ r ∈ pPowerRat p, p • r = q := by
  rintro _ ⟨j, m, rfl⟩; have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  exact ⟨(j : ℚ) / (p : ℚ) ^ (m + 1), ⟨j, m + 1, rfl⟩, by rw [nsmul_eq_mul, pow_succ']; field_simp⟩
/-- For every odd prime `p > 2`, `pPowerRat p` is not $2$-divisible. -/
theorem not_isTwoDivisible_pPowerRat {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ¬ IsTwoDivisible (pPowerRat p) := fun hdiv ↦ by
  obtain ⟨⟨_, j, m, rfl⟩, hx⟩ := hdiv ⟨1, one_mem_pPowerRat p⟩
  have h1 : (2 : ℚ) * (j / (p : ℚ) ^ m) = 1 := by simpa [nsmul_eq_mul] using congrArg Subtype.val hx
  have : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero); field_simp at h1
  have hn : 2 * j.natAbs = p ^ m := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using
      congrArg Int.natAbs (by exact_mod_cast h1 : (2 : ℤ) * j = (p : ℤ) ^ m)
  have := ((Nat.dvd_prime hp).mp
    (Nat.prime_two.dvd_of_dvd_pow ⟨j.natAbs, hn.symm⟩)).resolve_left (by decide); omega
/-- Subgroup $\frac{1}{n}\mathbb{Z}$ of $\mathbb{Q}$. -/
@[expose] def intOverRat (n : ℕ+) : AddSubgroup ℚ := AddSubgroup.zmultiples (1 / (n : ℚ))
/-- Membership characterization for `intOverRat n`. -/
@[simp, grind =] theorem mem_intOverRat (n : ℕ+) {q : ℚ} :
    q ∈ intOverRat n ↔ ∃ i : ℤ, q = (i : ℚ) / (n : ℚ) := by
  simp only [intOverRat, AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one_div, eq_comm]
/-- `1` belongs to `intOverRat n`. -/
theorem one_mem_intOverRat (n : ℕ+) : (1 : ℚ) ∈ intOverRat n :=
  (mem_intOverRat n).mpr ⟨n, by rw [Int.cast_natCast, div_self (Nat.cast_ne_zero.mpr n.ne_zero)]⟩
/-- Canonical unit `1 : intOverRat n`. -/
@[expose] def intOverRatUnit (n : ℕ+) : intOverRat n := ⟨1, one_mem_intOverRat n⟩
/-- Underlying rational value of `intOverRatUnit n` is `1`. -/
@[simp, grind =] lemma val_intOverRatUnit (n : ℕ+) : (intOverRatUnit n).1 = 1 := rfl
/-- Nonnegativity of `intOverRatUnit n`. -/
instance instFactZeroLeIntOverRatUnit (n : ℕ+) : Fact ((0 : intOverRat n) ≤ intOverRatUnit n) :=
  ⟨Subtype.coe_le_coe.mp zero_le_one⟩
/-- Subgroup $\frac{1}{n}\mathbb{D}$ of $\mathbb{Q}$, $\{i / (n \cdot 2^k)\}$. -/
@[expose] def dyadicOverRat (n : ℕ+) : AddSubgroup ℚ where
  carrier := {q : ℚ | ∃ (i : ℤ) (k : ℕ), q = (i : ℚ) / ((n : ℚ) * (2 : ℚ) ^ k)}
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by rintro _ ⟨i, k, rfl⟩; exact ⟨-i, k, by push_cast; ring⟩
  add_mem' := by
    rintro _ _ ⟨i₁, k₁, rfl⟩ ⟨i₂, k₂, rfl⟩; have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    exact ⟨i₁ * 2 ^ k₂ + i₂ * 2 ^ k₁, k₁ + k₂, by push_cast; rw [pow_add]; field_simp⟩
/-- Membership characterization for `dyadicOverRat n`. -/
@[simp, grind =] theorem mem_dyadicOverRat (n : ℕ+) {q : ℚ} :
    q ∈ dyadicOverRat n ↔ ∃ (i : ℤ) (k : ℕ), q = (i : ℚ) / ((n : ℚ) * (2 : ℚ) ^ k) := Iff.rfl
/-- `dyadicOverRat n` is $2$-divisible for every `n : ℕ+`. -/
theorem isTwoDivisible_dyadicOverRat (n : ℕ+) : IsTwoDivisible (dyadicOverRat n) := fun q ↦
  let ⟨i, k, hi⟩ := (mem_dyadicOverRat n).mp q.2
  ⟨⟨q.1 / 2, (mem_dyadicOverRat n).mpr ⟨i, k + 1, by rw [hi, pow_succ]; ring⟩⟩,
    Subtype.ext (by change 2 • (q.1 / 2) = q.1; rw [nsmul_eq_mul]; ring)⟩
/-- `intOverRat n ≤ dyadicOverRat n` for every `n : ℕ+`. -/
theorem intOverRat_le_dyadicOverRat (n : ℕ+) : intOverRat n ≤ dyadicOverRat n := fun _ hq ↦
  let ⟨i, hi⟩ := (mem_intOverRat n).mp hq; (mem_dyadicOverRat n).mpr ⟨i, 0, by simp [hi]⟩
/-- `1` belongs to `dyadicOverRat n`. -/
theorem one_mem_dyadicOverRat (n : ℕ+) : (1 : ℚ) ∈ dyadicOverRat n :=
  intOverRat_le_dyadicOverRat n (one_mem_intOverRat n)
/-- Canonical unit `1 : dyadicOverRat n`. -/
@[expose] def dyadicOverRatUnit (n : ℕ+) : dyadicOverRat n := ⟨1, one_mem_dyadicOverRat n⟩
/-- Underlying rational value of `dyadicOverRatUnit n` is `1`. -/
@[simp, grind =] lemma val_dyadicOverRatUnit (n : ℕ+) : (dyadicOverRatUnit n).1 = 1 := rfl
/-- Nonnegativity of `dyadicOverRatUnit n`. -/
instance instFactZeroLeDyadicOverRatUnit (n : ℕ+) :
    Fact ((0 : dyadicOverRat n) ≤ dyadicOverRatUnit n) := ⟨Subtype.coe_le_coe.mp zero_le_one⟩
/-- `dyadicOverRat 1 = dyadicRat.toAddSubgroup`. -/
theorem dyadicOverRat_one_eq_dyadicRat : dyadicOverRat 1 = dyadicRat.toAddSubgroup := by
  ext q; simp [mem_dyadicOverRat, mem_dyadicRat]
private theorem dyadicOverRat_two_eq_dyadicRat : dyadicOverRat 2 = dyadicRat.toAddSubgroup := by
  ext q; rw [mem_dyadicOverRat, Subring.mem_toAddSubgroup, mem_dyadicRat]
  exact ⟨fun ⟨i, k, h⟩ ↦ ⟨i, k + 1, by push_cast at h ⊢; rw [h, pow_succ']⟩,
    fun ⟨m, k, h⟩ ↦ ⟨2 * m, k, by push_cast at h ⊢; rw [h]; ring⟩⟩
/-- Every `h ∈ dyadicOverRat n` satisfies `(2 ^ k) • h ∈ intOverRat n` for some `k : ℕ`. -/
theorem exists_pow_two_nsmul_mem_intOverRat (n : ℕ+) :
    ∀ h ∈ dyadicOverRat n, ∃ k : ℕ, ∃ g ∈ intOverRat n, (2 ^ k) • h = g := by
  rintro _ ⟨i, k, rfl⟩; have : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact ⟨k, (i : ℚ) / n, (mem_intOverRat n).mpr ⟨i, rfl⟩,
    by rw [nsmul_eq_mul]; push_cast; field_simp⟩
/-- Unital $\ell$-group isomorphism `(intOverRat n, 1) ≃ (ℤ, n)`. -/
noncomputable def intOverRatOrderIsoInt (n : ℕ+) :
    UnitalOrderAddMonoidIso (intOverRat n) ℤ (intOverRatUnit n) (n : ℤ) :=
  let hp : (0 : ℚ) < n := Nat.cast_pos.mpr n.pos
  (⟨(LatticeAddMonoidHom.ofMapSup
    ⟨⟨fun i : ℤ ↦ (⟨(i : ℚ) / n, (mem_intOverRat n).mpr ⟨i, rfl⟩⟩ : intOverRat n),
      Subtype.ext (by simp)⟩, fun _ _ ↦ Subtype.ext (by push_cast; ring)⟩
    fun a b ↦ Subtype.ext (by rcases le_total a b with h | h <;>
      simp [h, div_le_div_of_nonneg_right, hp.le])).toOrderAddMonoidIso
      ⟨fun _ _ h ↦ Int.cast_injective ((div_left_inj₀ hp.ne').mp (congrArg Subtype.val h)),
       fun q ↦ let ⟨i, hi⟩ := (mem_intOverRat n).mp q.2; ⟨i, Subtype.ext hi.symm⟩⟩,
    Subtype.ext (div_self hp.ne')⟩ :
    UnitalOrderAddMonoidIso ℤ (intOverRat n) (n : ℤ) (intOverRatUnit n)).symm
/-- Pseudo MV-equiv `UnitIntervalPseudoMV (intOverRat n) 1 ≃ UnitIntervalPseudoMV ℤ n`. -/
noncomputable def unitIntervalIntOverRatPseudoMVEquivInt (n : ℕ+) [Fact ((0 : ℤ) ≤ (n : ℤ))] :
    PseudoMVEquiv (UnitIntervalPseudoMV (intOverRat n) (intOverRatUnit n))
      (UnitIntervalPseudoMV ℤ (n : ℤ)) := mapEquiv (intOverRatOrderIsoInt n)
/-- MV-equiv `UnitIntervalPseudoMV (intOverRat n) 1 ≃ UnitIntervalPseudoMV ℤ n`. -/
noncomputable def unitIntervalIntOverRatEquivInt (n : ℕ+) [Fact ((0 : ℤ) ≤ (n : ℤ))] :
    MVEquiv (UnitIntervalPseudoMV (intOverRat n) (intOverRatUnit n))
      (UnitIntervalPseudoMV ℤ (n : ℤ)) :=
  MVEquiv.equivPseudoMVEquiv.symm (pmvTrans (pmvSymm (unitIntervalPMVToMVEquiv _ _))
    (pmvTrans (unitIntervalIntOverRatPseudoMVEquivInt n) (unitIntervalPMVToMVEquiv _ _)))
private theorem dyadicOverRat_sup_coprime (a b : ℕ+) (hcop : Nat.Coprime a b) :
    dyadicOverRat a ⊔ dyadicOverRat b = dyadicOverRat (a * b) := by
  have ha0 : (a : ℚ) ≠ 0 := (by positivity); have hb0 : (b : ℚ) ≠ 0 := (by positivity)
  refine le_antisymm (sup_le (by rintro _ ⟨i, k, rfl⟩; exact ⟨i * b, k, by push_cast; field_simp⟩)
    (by rintro _ ⟨i, k, rfl⟩; exact ⟨i * a, k, by push_cast; field_simp⟩)) ?_
  rintro _ ⟨i, k, rfl⟩
  have hbez : (1 : ℚ) = a * Nat.gcdA a b + b * Nat.gcdB a b := by exact_mod_cast
    (by simpa [hcop.gcd_eq_one] using Nat.gcd_eq_gcd_ab a b :
      (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b)
  have h2k : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  exact (show (i : ℚ) / (((a * b : ℕ+) : ℕ) * (2 : ℚ) ^ k) = ((i * Nat.gcdB a b : ℤ) : ℚ) /
      (a * (2 : ℚ) ^ k) + ((i * Nat.gcdA a b : ℤ) : ℚ) / (b * (2 : ℚ) ^ k) by
    push_cast; field_simp; linear_combination (i : ℚ) * hbez) ▸ AddSubgroup.add_mem _
    ((le_sup_left : dyadicOverRat a ≤ _) ⟨_, k, rfl⟩)
    ((le_sup_right : _ ≤ dyadicOverRat a ⊔ dyadicOverRat b) ⟨_, k, rfl⟩)
private lemma pnat_prod_val {ι : Type*} (s : Finset ι) (f : ι → ℕ+) :
    ((∏ i ∈ s, f i : ℕ+) : ℕ) = ∏ i ∈ s, (f i : ℕ) :=
  map_prod (⟨⟨(↑), rfl⟩, fun _ _ ↦ rfl⟩ : ℕ+ →* ℕ) f s
/-- Prime-power decomposition (`main.tex:1052`): `⨆ i, dyadicOverRat (p i ^ e i) = dyadicOverRat n`
for pairwise distinct primes `p : Fin k → ℕ` with `0 < k`. -/
theorem iSup_dyadicOverRat_primePow {k : ℕ} (hk : 0 < k) {p : Fin k → ℕ} {e : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) :
    (⨆ i : Fin k, dyadicOverRat ⟨p i ^ e i, pow_pos (hp i).pos (e i)⟩) =
      dyadicOverRat ⟨∏ i : Fin k, p i ^ e i,
        Finset.prod_pos fun i _ ↦ pow_pos (hp i).pos (e i)⟩ := by
  let f : Fin k → ℕ+ := fun i ↦ ⟨p i ^ e i, pow_pos (hp i).pos (e i)⟩
  have hfin (s : Finset (Fin k)) (hs : s.Nonempty) :
      (⨆ i ∈ s, dyadicOverRat (f i)) = dyadicOverRat (∏ i ∈ s, f i) := by
    classical induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert a t ha ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simp
      · rw [Finset.iSup_insert, Finset.prod_insert ha, ih ht, dyadicOverRat_sup_coprime _ _ (by
          rw [pnat_prod_val]; exact Nat.Coprime.prod_right fun i hi ↦
            ((hp a).coprime_iff_not_dvd.mpr fun h ↦ ha <|
              (hp_inj (((Nat.dvd_prime (hp i)).mp h).resolve_left (hp a).ne_one)) ▸ hi).pow
              (e a) (e i))]
  rw [← show (∏ i : Fin k, f i) = ⟨∏ i : Fin k, p i ^ e i,
      Finset.prod_pos fun i _ ↦ pow_pos (hp i).pos (e i)⟩ from Subtype.ext (pnat_prod_val _ f)]
  simpa [f] using hfin Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩
-- ## Examples (1)-(4): Rational and Dyadic Subgroups

/-- `UnitIntervalPseudoMV ℤ (1 : ℤ)` is Boolean. -/
theorem isBooleanPseudoMV_unitInterval_int_one : @IsBooleanPseudoMV
    (UnitIntervalPseudoMV ℤ (1 : ℤ)) (MVAlgebra.toPseudoMVAlgebra _) := fun x ↦ by
  let _ : PseudoMVAlgebra (UnitIntervalPseudoMV ℤ (1 : ℤ)) := MVAlgebra.toPseudoMVAlgebra _
  rw [isBooleanElement_iff]; exact ext (by
    have := x.val_nonneg; have := x.val_le_unit; change ((x.val + x.val) ⊓ 1 : ℤ) = x.val; omega)
/-- Canonical unital embedding `ℤ → dyadicRat`. -/
@[expose] def intToDyadicRatHom : UnitalLatticeAddMonoidHom ℤ dyadicRat 1 1 :=
  ⟨LatticeAddMonoidHom.ofMapSup
    ⟨⟨fun z ↦ ⟨z, intCast_mem_dyadicRat z⟩, Subtype.ext Int.cast_zero⟩,
      fun _ _ ↦ Subtype.ext (Int.cast_add _ _)⟩
    (fun a b ↦ Subtype.ext (Monotone.map_sup (fun _ _ ↦ Int.cast_le.mpr) a b)),
    Subtype.ext Int.cast_one⟩
/-- Underlying rational value of `intToDyadicRatHom z`. -/
@[simp, grind =] lemma val_intToDyadicRatHom (z : ℤ) : (intToDyadicRatHom z).1 = (z : ℚ) := rfl
/-- Example `\label{ex:D(M)}`(1) (`main.tex:1044`): for $M_1 = \Gamma(\mathbb{Z}, 1)$,
`D(M₁) = M₁`, while `UnitIntervalPseudoMV dyadicRat 1` is its strict square root closure. -/
theorem ex1_closures_int_one :
    let M₁ := UnitIntervalPseudoMV ℤ (1 : ℤ)
    let _ : Fact ((0 : dyadicRat) ≤ 1) := ⟨Subtype.coe_le_coe.mp zero_le_one⟩
    let D := UnitIntervalPseudoMV dyadicRat (1 : dyadicRat)
    let s : D → D := divSquareRoot isTwoDivisible_dyadicRat
      (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)
    IsSquareRootClosure (id : M₁ → M₁) (MVHom.id M₁) ∧
      IsStrictSquareRootClosure s (mapHom intToDyadicRatHom) ∧
      Nonempty (MVEquiv (mvStrictSquareRootClosure M₁) D) ∧ ¬ Nonempty (MVEquiv M₁ D) := by
  intro M₁ _ D s; have hbool := isBooleanPseudoMV_unitInterval_int_one
  have ⟨hs, hcl, _, heq, _, _⟩ := strictClosure_of_pow_two_bridge (MVEquiv.refl M₁)
    Order.isStrongOrderUnit_one_int isStrongOrderUnit_one_dyadicRat intToDyadicRatHom
    (fun _ _ h ↦ Int.cast_injective (congrArg (Subtype.val : dyadicRat → ℚ) h))
    isTwoDivisible_dyadicRat fun h ↦
      let ⟨k, m, hm⟩ := exists_pow_two_nsmul_eq_intCast_of_mem_dyadicRat h.2; ⟨k, m, Subtype.ext hm⟩
  have _ : Nontrivial M₁ := ⟨⟨0, 1, fun h ↦ absurd (congrArg val h) (by decide)⟩⟩
  exact ⟨isSquareRootClosure_id_of_isBoolean hbool, hcl, heq,
    not_mvEquiv_unitInterval_of_isBoolean hbool hs⟩
private theorem not_hasSquareRoot_unitInterval_pnat (n : ℕ+) (hn : 2 ≤ (n : ℕ)) :
    let _ : Fact ((0 : ℤ) ≤ (n : ℤ)) := ⟨Int.natCast_nonneg n⟩
    ¬ HasSquareRoot (UnitIntervalPseudoMV ℤ (n : ℤ)) := fun hhas ↦ by
  have _ : Fact ((0 : ℤ) ≤ (n : ℤ)) := ⟨Int.natCast_nonneg n⟩
  have hn2 : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  let x1 : UnitIntervalPseudoMV ℤ (n : ℤ) := ⟨1, zero_le_one, by omega⟩
  obtain ⟨r, hs⟩ := exists_strictSquareRoot_of_chain_hasSquareRoot
    ⟨x1, zero_lt_one, by change (1 : ℤ) < n; omega⟩ hhas
  have h0 := two_nsmul_val_apply_zero_of_isStrictSquareRoot hs
  have h1 := two_nsmul_val_apply_of_isStrictSquareRoot hs x1
  change 2 • (r x1).val = 1 + (n : ℤ) at h1; rw [two_nsmul] at h0 h1; omega
/-- For `n ≥ 2`, `UnitIntervalPseudoMV (intOverRat n) 1` has no Boolean prime normal ideals. -/
theorem booleanPrimeNormalIdeals_intOverRat_eq_empty (n : ℕ+) (hn : 2 ≤ (n : ℕ)) :
    @booleanPrimeNormalIdeals (UnitIntervalPseudoMV (intOverRat n) (intOverRatUnit n))
      (MVAlgebra.toPseudoMVAlgebra _) = ∅ := by
  have _ := subArchimedean (intOverRat n)
  have hp : (0 : ℚ) < 1 / n := one_div_pos.mpr (Nat.cast_pos.mpr n.pos)
  have hl : (1 / n : ℚ) < 1 := (div_lt_one (Nat.cast_pos.mpr n.pos)).mpr (Nat.cast_lt.mpr hn)
  exact booleanPrimeNormalIdeals_eq_empty_of_archimedean ⟨⟨⟨1 / n, (mem_intOverRat n).mpr
    ⟨1, by simp⟩⟩, Subtype.coe_le_coe.mp hp.le, Subtype.coe_le_coe.mp (by simpa using hl.le)⟩,
    Subtype.coe_lt_coe.mp hp, Subtype.coe_lt_coe.mp (by simpa using hl)⟩
/-- Unital $\ell$-group inclusion `(intOverRat n, 1) → (dyadicOverRat n, 1)`. -/
@[expose] def intOverRatToDyadicOverRat (n : ℕ+) :
    UnitalLatticeAddMonoidHom (intOverRat n) (dyadicOverRat n)
      (intOverRatUnit n) (dyadicOverRatUnit n) where
  toFun g := ⟨g.1, intOverRat_le_dyadicOverRat n g.2⟩
  map_zero' := rfl; map_add' _ _ := rfl; map_sup' _ _ := rfl; map_inf' _ _ := rfl; map_unit' := rfl
/-- Underlying rational value of `intOverRatToDyadicOverRat n g`. -/
@[simp, grind =] lemma val_intOverRatToDyadicOverRat (n : ℕ+) (g : intOverRat n) :
    (intOverRatToDyadicOverRat n g).1 = g.1 := rfl
/-- General Example `\label{ex:D(M)}`(2)–(4) (`main.tex:1046-1055`): for `n ≥ 2`,
`UnitIntervalPseudoMV (dyadicOverRat n) 1` gives both closures of `intOverRat n` and `ℤ/n`. -/
theorem ex2_to_4_closures_nat (n : ℕ+) (hn : 2 ≤ (n : ℕ)) :
    let _ : Fact ((0 : ℤ) ≤ (n : ℤ)) := ⟨Int.natCast_nonneg n⟩
    let Mℤ := UnitIntervalPseudoMV ℤ (n : ℤ); let e := unitIntervalIntOverRatEquivInt n
    let D := UnitIntervalPseudoMV (dyadicOverRat n) (dyadicOverRatUnit n)
    let s : D → D := divSquareRoot (isTwoDivisible_dyadicOverRat n)
      (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)
    IsStrictSquareRootClosure s (mapHom (intOverRatToDyadicOverRat n)) ∧
      IsSquareRootClosure s (unitIntervalMapMVHom (intOverRatToDyadicOverRat n)) ∧
      IsStrictSquareRootClosure s ((mapHom (intOverRatToDyadicOverRat n)).comp
        (unitIntervalIntOverRatPseudoMVEquivInt n).symm.toPseudoMVHom) ∧
      IsSquareRootClosure s
        ((unitIntervalMapMVHom (intOverRatToDyadicOverRat n)).comp e.symm.toMVHom) ∧
      Nonempty (MVEquiv (mvStrictSquareRootClosure Mℤ) D) ∧
      ¬ Function.Surjective (mapHom (intOverRatToDyadicOverRat n)) ∧ ¬ HasSquareRoot Mℤ := by
  intro _ Mℤ e D s
  have hu := isStrongOrderUnit_sub_one (intOverRat n) (intOverRatUnit n) rfl
  have hv := isStrongOrderUnit_sub_one (dyadicOverRat n) (dyadicOverRatUnit n) rfl
  have hinj : Function.Injective (intOverRatToDyadicOverRat n) :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : dyadicOverRat n → ℚ) h)
  have hex h : ∃ (k : ℕ) (g : intOverRat n), (2 ^ k) • h = intOverRatToDyadicOverRat n g :=
    let ⟨k, g, hg, hk⟩ := exists_pow_two_nsmul_mem_intOverRat n h.1 h.2
    ⟨k, ⟨g, hg⟩, Subtype.ext hk⟩
  have ⟨_, hclS, _, _, hclM, hsurjFn⟩ := strictClosure_of_pow_two_bridge (MVEquiv.refl _) hu hv
    (intOverRatToDyadicOverRat n) hinj (isTwoDivisible_dyadicOverRat n) hex
  have ⟨_, _, _, heqℤ, _, _⟩ := strictClosure_of_pow_two_bridge e.symm hu hv
    (intOverRatToDyadicOverRat n) hinj (isTwoDivisible_dyadicOverRat n) hex
  have hsq := hclM (booleanPrimeNormalIdeals_intOverRat_eq_empty n hn)
  have hnot := not_hasSquareRoot_unitInterval_pnat n hn
  exact ⟨hclS, hsq, hclS.of_equiv_left (unitIntervalIntOverRatPseudoMVEquivInt n).symm,
    hsq.of_equiv_left e.symm, heqℤ, hsurjFn fun h ↦
      hnot ((PseudoMVEquiv.hasSquareRoot_iff (unitIntervalIntOverRatPseudoMVEquivInt n)).mp h),
    hnot⟩
/-- Specialization of Example `\label{ex:D(M)}`(2) (`main.tex:1046`): for `M₂ = Γ(ℤ, 2)`,
`UnitIntervalPseudoMV dyadicRat 1` is both strict and ordinary square root closure of `M₂`. -/
theorem ex2_closures_two :
    let _ : Fact ((0 : ℤ) ≤ 2) := ⟨by decide⟩
    let _ : Fact ((0 : dyadicRat) ≤ 1) := ⟨Subtype.coe_le_coe.mp zero_le_one⟩
    let M₂ := UnitIntervalPseudoMV ℤ (2 : ℤ)
    let D := UnitIntervalPseudoMV dyadicRat (1 : dyadicRat)
    let s : D → D := divSquareRoot isTwoDivisible_dyadicRat
      (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)
    ∃ j : MVHom M₂ D,
      @IsStrictSquareRootClosure M₂ D (MVAlgebra.toPseudoMVAlgebra M₂)
        (MVAlgebra.toPseudoMVAlgebra D) s j.toPseudoMVHom ∧
        IsSquareRootClosure s j ∧ Nonempty (MVEquiv (mvStrictSquareRootClosure M₂) D) ∧
        ¬ Nonempty (MVEquiv M₂ D) ∧ ¬ HasSquareRoot M₂ := by
  intro _ _ M₂ D s
  have hmem2 {q : ℚ} : q ∈ dyadicOverRat 2 ↔ q ∈ dyadicRat := by
    rw [← Subring.mem_toAddSubgroup, dyadicOverRat_two_eq_dyadicRat]
  let ι2 : UnitalLatticeAddMonoidHom (intOverRat 2) dyadicRat (intOverRatUnit 2) 1 :=
    ⟨LatticeAddMonoidHom.ofMapSup ⟨⟨fun g ↦ ⟨g.1, hmem2.mp (intOverRat_le_dyadicOverRat 2 g.2)⟩,
      rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl, rfl⟩
  have ⟨hs, _, hclMV, heq, hsqFn, _⟩ := strictClosure_of_pow_two_bridge
    (@MVEquiv.symm _ M₂ _ _ (@unitIntervalIntOverRatEquivInt 2 ‹_›))
    (isStrongOrderUnit_sub_one (intOverRat 2) (intOverRatUnit 2) rfl)
    isStrongOrderUnit_one_dyadicRat ι2
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : dyadicRat → ℚ) h))
    isTwoDivisible_dyadicRat fun h ↦
      let ⟨k, g, hg, hk⟩ := exists_pow_two_nsmul_mem_intOverRat 2 h.1 (hmem2.mpr h.2)
      ⟨k, ⟨g, hg⟩, Subtype.ext hk⟩
  have hnot := not_hasSquareRoot_unitInterval_pnat 2 (le_refl 2)
  exact ⟨_, hclMV, hsqFn (booleanPrimeNormalIdeals_eq_empty_of_archimedean
    ⟨⟨1, zero_le_one, by decide⟩, one_pos, by decide⟩), heq,
    not_mvEquiv_unitInterval_of_not_hasSquareRoot hnot hs.isSquareRoot, hnot⟩
/-- Specialization of Example `\label{ex:D(M)}`(3) (`main.tex:1048`): for any prime `p`,
`UnitIntervalPseudoMV (dyadicOverRat ⟨p, hp.pos⟩) 1` gives both closures of `M_p`. -/
theorem ex3_closures_prime {p : ℕ} (hp : p.Prime) :
    let n : ℕ+ := ⟨p, hp.pos⟩; let _ : Fact ((0 : ℤ) ≤ (n : ℤ)) := ⟨Int.natCast_nonneg n⟩
    let D := UnitIntervalPseudoMV (dyadicOverRat n) (dyadicOverRatUnit n)
    let s : D → D := divSquareRoot (isTwoDivisible_dyadicOverRat n)
      (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)
    IsStrictSquareRootClosure s ((mapHom (intOverRatToDyadicOverRat n)).comp
        (unitIntervalIntOverRatPseudoMVEquivInt n).symm.toPseudoMVHom) ∧
      IsSquareRootClosure s ((unitIntervalMapMVHom (intOverRatToDyadicOverRat n)).comp
          (unitIntervalIntOverRatEquivInt n).symm.toMVHom) ∧
      Nonempty (MVEquiv (mvStrictSquareRootClosure (UnitIntervalPseudoMV ℤ (n : ℤ))) D) ∧
      ¬ HasSquareRoot (UnitIntervalPseudoMV ℤ (n : ℤ)) :=
  let ⟨_, _, h1, h2, h3, _, h4⟩ := ex2_to_4_closures_nat ⟨p, hp.pos⟩ hp.two_le; ⟨h1, h2, h3, h4⟩
/-- Specialization of Example `\label{ex:D(M)}`(4) (`main.tex:1050-1055`): for
`n = ∏ i : Fin k, p i ^ e i` (`0 < k`, `1 ≤ e i`, distinct primes), `⨆ i` gives `D(M_n)`/C. -/
theorem ex4_closures_composite {k : ℕ} (hk : 0 < k) {p : Fin k → ℕ} {e : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) (he : ∀ i, 1 ≤ e i) :
    let n : ℕ+ := ⟨∏ i : Fin k, p i ^ e i, Finset.prod_pos fun i _ ↦ pow_pos (hp i).pos (e i)⟩
    let _ : Fact ((0 : ℤ) ≤ (n : ℤ)) := ⟨Int.natCast_nonneg n⟩
    let D := UnitIntervalPseudoMV (dyadicOverRat n) (dyadicOverRatUnit n)
    let s : D → D := divSquareRoot (isTwoDivisible_dyadicOverRat n)
      (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)
    (⨆ i : Fin k, dyadicOverRat ⟨p i ^ e i, pow_pos (hp i).pos (e i)⟩) = dyadicOverRat n ∧
      IsStrictSquareRootClosure s ((mapHom (intOverRatToDyadicOverRat n)).comp
          (unitIntervalIntOverRatPseudoMVEquivInt n).symm.toPseudoMVHom) ∧
      IsSquareRootClosure s ((unitIntervalMapMVHom (intOverRatToDyadicOverRat n)).comp
          (unitIntervalIntOverRatEquivInt n).symm.toMVHom) ∧
      Nonempty (MVEquiv (mvStrictSquareRootClosure (UnitIntervalPseudoMV ℤ (n : ℤ))) D) ∧
      ¬ HasSquareRoot (UnitIntervalPseudoMV ℤ (n : ℤ)) := by
  intro n _ D s
  obtain ⟨_, _, h1, h2, h3, _, h4⟩ := ex2_to_4_closures_nat n <| (hp ⟨0, hk⟩).two_le.trans <|
    (Nat.le_self_pow (Nat.ne_zero_of_lt (he ⟨0, hk⟩)) _).trans <|
      Nat.le_of_dvd n.pos (Finset.dvd_prod_of_mem (fun i ↦ p i ^ e i) (Finset.mem_univ ⟨0, hk⟩))
  exact ⟨iSup_dyadicOverRat_primePow hk hp hp_inj, h1, h2, h3, h4⟩
-- ## Examples (1)-(4) -> Example 5: Chang's MV-Algebra

/-- Unital $\ell$-group inclusion `LexLatticeProd ℤ ℤ → LexLatticeProd dyadicRat dyadicRat`. -/
@[expose] def lexIntToLexDyadic :
    UnitalLatticeAddMonoidHom (LexLatticeProd ℤ ℤ) (LexLatticeProd dyadicRat dyadicRat)
      ⟨1, 0⟩ ⟨1, 0⟩ :=
  ⟨LatticeAddMonoidHom.ofMapSup
    ⟨⟨fun p ↦ ⟨⟨p.fst, intCast_mem_dyadicRat p.fst⟩, ⟨p.snd, intCast_mem_dyadicRat p.snd⟩⟩,
      LexLatticeProd.ext (Subtype.ext Int.cast_zero) (Subtype.ext Int.cast_zero)⟩,
      fun _ _ ↦ LexLatticeProd.ext (Subtype.ext (Int.cast_add _ _))
        (Subtype.ext (Int.cast_add _ _))⟩
    (fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ by
      dsimp; rcases lt_trichotomy a₁ b₁ with h | rfl | h
      · rw [LexLatticeProd.sup_of_lt h,
          LexLatticeProd.sup_of_lt (Subtype.coe_lt_coe.mp (Int.cast_lt.mpr h))]
      · rw [LexLatticeProd.sup_same, LexLatticeProd.sup_same]
        exact LexLatticeProd.ext rfl (Subtype.ext (by
          rcases le_total a₂ b₂ with s | s <;> simp [s]))
      · rw [LexLatticeProd.sup_of_gt h,
          LexLatticeProd.sup_of_gt (Subtype.coe_lt_coe.mp (Int.cast_lt.mpr h))]),
    LexLatticeProd.ext (Subtype.ext Int.cast_one) (Subtype.ext Int.cast_zero)⟩
/-- First coordinate value of `lexIntToLexDyadic p`. -/
@[simp, grind =] lemma fst_lexIntToLexDyadic (p : LexLatticeProd ℤ ℤ) :
    (lexIntToLexDyadic p).fst.1 = (p.fst : ℚ) := rfl
/-- Second coordinate value of `lexIntToLexDyadic p`. -/
@[simp, grind =] lemma snd_lexIntToLexDyadic (p : LexLatticeProd ℤ ℤ) :
    (lexIntToLexDyadic p).snd.1 = (p.snd : ℚ) := rfl
/-- Example `\label{ex:D(M)}`(5) (`main.tex:1056`, strict closure half):
`UnitIntervalPseudoMV (LexLatticeProd dyadicRat dyadicRat) ⟨1, 0⟩` is `C(M)` properly. -/
theorem ex5_strictClosure_changMV :
    let _ : IsOrderedAddMonoid (LexLatticeProd ℤ ℤ) :=
      ⟨fun _ _ h c ↦ add_le_add_left h c, fun _ _ h c ↦ add_le_add_right h c⟩
    let _ : IsOrderedAddMonoid (LexLatticeProd dyadicRat dyadicRat) :=
      ⟨fun _ _ h c ↦ add_le_add_left h c, fun _ _ h c ↦ add_le_add_right h c⟩
    let _ : Fact ((0 : LexLatticeProd ℤ ℤ) ≤ ⟨1, 0⟩) :=
      ⟨LexLatticeProd.le_iff.mpr (Or.inl one_pos)⟩
    let _ : Fact ((0 : LexLatticeProd dyadicRat dyadicRat) ≤ ⟨1, 0⟩) :=
      ⟨LexLatticeProd.le_iff.mpr (Or.inl (Subtype.coe_lt_coe.mp zero_lt_one))⟩
    let M := UnitIntervalPseudoMV (LexLatticeProd ℤ ℤ) ⟨1, 0⟩
    let D := UnitIntervalPseudoMV (LexLatticeProd dyadicRat dyadicRat) ⟨1, 0⟩
    let hdiv : IsTwoDivisible (LexLatticeProd dyadicRat dyadicRat) := fun p ↦
      ⟨⟨isTwoDivisible_dyadicRat.half p.fst, isTwoDivisible_dyadicRat.half p.snd⟩,
        LexLatticeProd.ext (isTwoDivisible_dyadicRat.two_nsmul_half _)
          (isTwoDivisible_dyadicRat.two_nsmul_half _)⟩
    let s : D → D := divSquareRoot hdiv (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)
    IsStrictSquareRootClosure s (mapHom lexIntToLexDyadic) ∧
      Nonempty (MVEquiv (mvStrictSquareRootClosure M) D) ∧
      ¬ Function.Surjective (mapHom lexIntToLexDyadic) ∧ ¬ Nonempty (MVEquiv M D) := by
  intro _ _ _ _ M D hdiv s
  have ⟨hs, hcl, _, heq, _, _⟩ := strictClosure_of_pow_two_bridge (MVEquiv.refl M)
    (LexLatticeProd.isStrongOrderUnit_mk_of_pos Order.isStrongOrderUnit_one_int Int.zero_lt_one 0)
    (LexLatticeProd.isStrongOrderUnit_mk_of_pos isStrongOrderUnit_one_dyadicRat
      (Subtype.coe_lt_coe.mp zero_lt_one) 0) lexIntToLexDyadic
    (fun _ _ h ↦ LexLatticeProd.ext (Int.cast_injective (Subtype.ext_iff.mp (congrArg (·.fst) h)))
      (Int.cast_injective (Subtype.ext_iff.mp (congrArg (·.snd) h))))
    hdiv fun h ↦ by
      obtain ⟨k₁, m₁, hm₁⟩ := exists_pow_two_nsmul_eq_intCast_of_mem_dyadicRat h.fst.2
      obtain ⟨k₂, m₂, hm₂⟩ := exists_pow_two_nsmul_eq_intCast_of_mem_dyadicRat h.snd.2
      exact ⟨k₁ + k₂, ⟨(2 ^ k₂ : ℤ) * m₁, (2 ^ k₁ : ℤ) * m₂⟩, LexLatticeProd.ext (Subtype.ext
        (pow_two_add_nsmul_eq hm₁)) (Subtype.ext (Nat.add_comm k₁ k₂ ▸ pow_two_add_nsmul_eq hm₂))⟩
  refine ⟨hcl, heq, fun hsurj ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hsurj ⟨⟨⟨1 / 2, ⟨1, 1, by norm_num⟩⟩, 0⟩,
      LexLatticeProd.le_iff.mpr (Or.inl (by norm_num : (0 : ℚ) < 1 / 2)),
      LexLatticeProd.le_iff.mpr (Or.inl (by norm_num : (1 / 2 : ℚ) < 1))⟩
    have hfst : (x.val.fst : ℚ) = 1 / 2 := congrArg (fun z : D ↦ z.val.fst.1) hx
    have : (2 * x.val.fst : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * x.val.fst = 1)
    omega
  · obtain ⟨r, hr⟩ := (@PseudoMVEquiv.hasStrictSquareRoot_iff M D (MVAlgebra.toPseudoMVAlgebra M)
      (@MVAlgebra.toPseudoMVAlgebra D UnitIntervalPseudoMV.instMVAlgebra)
      (MVEquiv.equivPseudoMVEquiv e)).mpr ⟨s, isStrictSquareRoot_unitInterval_mv _ hs⟩
    have hr0 := congrArg (fun z : M ↦ z.val.fst)
      (@IsStrictSquareRoot.apply_zero_eq_pNegL M (MVAlgebra.toPseudoMVAlgebra M) r hr)
    rw [MVAlgebra.pNegL_toPseudoMVAlgebra, val_mvNeg, LexLatticeProd.sub_fst] at hr0
    dsimp at hr0; omega

-- ## Example 6: Irrational Parameter

/-- Additive subgroup $G(\alpha) = \{m + n \alpha \mid m, n \in \mathbb{Z}\}$ of $\mathbb{R}$. -/
@[expose] def irrationalSpanGroup (α : ℝ) : AddSubgroup ℝ where
  carrier := {r : ℝ | ∃ m n : ℤ, r = (m : ℝ) + (n : ℝ) * α}; zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by rintro _ ⟨m, n, rfl⟩; exact ⟨-m, -n, by push_cast; ring⟩
  add_mem' := by rintro _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩; exact ⟨m₁+m₂, n₁+n₂, by push_cast; ring⟩
/-- Membership characterization for `irrationalSpanGroup α`. -/
@[simp, grind =] theorem mem_irrationalSpanGroup (α : ℝ) {r : ℝ} :
    r ∈ irrationalSpanGroup α ↔ ∃ m n : ℤ, r = (m : ℝ) + (n : ℝ) * α := Iff.rfl
/-- `1` belongs to `irrationalSpanGroup α`. -/
theorem one_mem_irrationalSpanGroup (α : ℝ) : (1 : ℝ) ∈ irrationalSpanGroup α := ⟨1, 0, by simp⟩
/-- `α` belongs to `irrationalSpanGroup α`. -/
theorem self_mem_irrationalSpanGroup (α : ℝ) : α ∈ irrationalSpanGroup α := ⟨0, 1, by simp⟩
/-- Canonical unit `1 : irrationalSpanGroup α`. -/
@[expose] def irrationalSpanUnit (α : ℝ) : irrationalSpanGroup α :=
  ⟨1, one_mem_irrationalSpanGroup α⟩
/-- Underlying real value of `irrationalSpanUnit α` is `1`. -/
@[simp, grind =] lemma val_irrationalSpanUnit (α : ℝ) : (irrationalSpanUnit α).1 = 1 := rfl
/-- Nonnegativity of `irrationalSpanUnit α`. -/
instance instFactZeroLeIrrationalSpanUnit (α : ℝ) :
    Fact ((0 : irrationalSpanGroup α) ≤ irrationalSpanUnit α) := ⟨Subtype.coe_le_coe.mp zero_le_one⟩
/-- Additive subgroup $\mathbb{D}(\alpha) = \{d + m \alpha / 2^n\}$ of $\mathbb{R}$. -/
@[expose] def irrationalDyadicGroup (α : ℝ) : AddSubgroup ℝ where
  carrier := {r : ℝ | ∃ d ∈ dyadicRat, ∃ (m : ℤ) (n : ℕ), r = (d : ℝ) + (m : ℝ) * α / 2 ^ n}
  zero_mem' := ⟨0, dyadicRat.zero_mem, 0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨d, hd, m, n, rfl⟩; exact ⟨-d, dyadicRat.neg_mem hd, -m, n, by push_cast; ring⟩
  add_mem' := by rintro _ _ ⟨d₁, hd₁, m₁, n₁, rfl⟩ ⟨d₂, hd₂, m₂, n₂, rfl⟩; exact ⟨d₁ + d₂,
    dyadicRat.add_mem hd₁ hd₂, m₁ * 2 ^ n₂ + m₂ * 2 ^ n₁, n₁ + n₂,
    by push_cast; rw [pow_add]; field_simp; ring⟩
/-- Membership characterization for `irrationalDyadicGroup α`. -/
@[simp, grind =] theorem mem_irrationalDyadicGroup (α : ℝ) {r : ℝ} : r ∈ irrationalDyadicGroup α ↔
    ∃ d ∈ dyadicRat, ∃ (m : ℤ) (n : ℕ), r = (d : ℝ) + (m : ℝ) * α / 2 ^ n := Iff.rfl
/-- `irrationalSpanGroup α ≤ irrationalDyadicGroup α`. -/
theorem irrationalSpanGroup_le_irrationalDyadicGroup (α : ℝ) :
    irrationalSpanGroup α ≤ irrationalDyadicGroup α := fun _ hr ↦
  let ⟨m, n, hm⟩ := (mem_irrationalSpanGroup α).mp hr
  ⟨(m : ℚ), intCast_mem_dyadicRat m, n, 0, by simp [hm]⟩
/-- `1` belongs to `irrationalDyadicGroup α`. -/
theorem one_mem_irrationalDyadicGroup (α : ℝ) : (1 : ℝ) ∈ irrationalDyadicGroup α :=
  irrationalSpanGroup_le_irrationalDyadicGroup α (one_mem_irrationalSpanGroup α)
/-- Canonical unit `1 : irrationalDyadicGroup α`. -/
@[expose] def irrationalDyadicUnit (α : ℝ) : irrationalDyadicGroup α :=
  ⟨1, one_mem_irrationalDyadicGroup α⟩
/-- Underlying real value of `irrationalDyadicUnit α` is `1`. -/
@[simp, grind =] lemma val_irrationalDyadicUnit (α : ℝ) : (irrationalDyadicUnit α).1 = 1 := rfl
/-- Nonnegativity of `irrationalDyadicUnit α`. -/
instance instFactZeroLeIrrationalDyadicUnit (α : ℝ) :
    Fact ((0 : irrationalDyadicGroup α) ≤ irrationalDyadicUnit α) :=
  ⟨Subtype.coe_le_coe.mp zero_le_one⟩
/-- `irrationalDyadicGroup α` is $2$-divisible. -/
theorem isTwoDivisible_irrationalDyadicGroup (α : ℝ) :
    IsTwoDivisible (irrationalDyadicGroup α) := fun r ↦
  let ⟨d, hd, m, n, hr⟩ := (mem_irrationalDyadicGroup α).mp r.2
  ⟨⟨r.1 / 2, (mem_irrationalDyadicGroup α).mpr ⟨d / 2, half_mem_dyadicRat hd, m, n + 1,
    by rw [hr, Rat.cast_div, Rat.cast_ofNat, pow_succ]; ring⟩⟩,
    Subtype.ext (by change 2 • (r.1 / 2) = r.1; rw [nsmul_eq_mul]; ring)⟩
/-- Unital $\ell$-group inclusion `irrationalSpanGroup α → irrationalDyadicGroup α`. -/
@[expose] def irrationalSpanToDyadic (α : ℝ) :
    UnitalLatticeAddMonoidHom (irrationalSpanGroup α) (irrationalDyadicGroup α)
      (irrationalSpanUnit α) (irrationalDyadicUnit α) where
  toFun r := ⟨r.1, irrationalSpanGroup_le_irrationalDyadicGroup α r.2⟩
  map_zero' := rfl; map_add' _ _ := rfl; map_sup' _ _ := rfl; map_inf' _ _ := rfl; map_unit' := rfl
/-- Underlying real value of `irrationalSpanToDyadic α r`. -/
@[simp, grind =] lemma val_irrationalSpanToDyadic (α : ℝ) (r : irrationalSpanGroup α) :
    (irrationalSpanToDyadic α r).1 = r.1 := rfl
/-- Subalgebra $M(\alpha) = \Gamma(G(\alpha), 1) \subseteq [0, 1]$. -/
abbrev irrationalMV (α : ℝ) : Type :=
  UnitIntervalPseudoMV (irrationalSpanGroup α) (irrationalSpanUnit α)
private lemma irrational_unit_witness {α : ℝ} (hpos : 0 < α) (hlt : α < 1 / 2) :
    ∃ x : irrationalMV α, 0 < x.val ∧ x.val < irrationalSpanUnit α :=
  ⟨⟨⟨α, self_mem_irrationalSpanGroup α⟩, Subtype.coe_le_coe.mp hpos.le,
    Subtype.coe_le_coe.mp (by simp; linarith)⟩,
    Subtype.coe_lt_coe.mp hpos, Subtype.coe_lt_coe.mp (by simp; linarith)⟩
/-- For irrational `α ∈ (0, 1/2)`, `irrationalMV α` admits no square root. -/
theorem not_hasSquareRoot_irrationalMV {α : ℝ} (hα : Irrational α)
    (hpos : 0 < α) (hlt : α < 1 / 2) : ¬ HasSquareRoot (irrationalMV α) := fun hhas ↦ by
  obtain ⟨r, hs⟩ :=
    exists_strictSquareRoot_of_chain_hasSquareRoot (irrational_unit_witness hpos hlt) hhas
  have hv := (congrArg Subtype.val (two_nsmul_val_apply_zero_of_isStrictSquareRoot hs)).trans
    (val_irrationalSpanUnit α)
  obtain ⟨m, n, hmn⟩ := (mem_irrationalSpanGroup α).mp (r 0).val.2
  rw [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat, hmn] at hv
  rcases eq_or_ne n 0 with rfl | hn
  · have : (2 * m : ℤ) = 1 := by exact_mod_cast (by push_cast at hv; linarith : (2 * m : ℝ) = 1)
    omega
  · exact (irrational_iff_ne_rational α).mp hα (1 - 2 * m) (2 * n) (by omega)
      (by push_cast; have : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn; field_simp; linarith)
/-- For `α ∈ (0, 1/2)`, `booleanPrimeNormalIdeals (irrationalMV α) = ∅`. -/
theorem booleanPrimeNormalIdeals_irrationalMV_eq_empty {α : ℝ} (hpos : 0 < α) (hlt : α < 1 / 2) :
    @booleanPrimeNormalIdeals (irrationalMV α) (MVAlgebra.toPseudoMVAlgebra _) = ∅ :=
  let _ := subArchimedean (irrationalSpanGroup α)
  booleanPrimeNormalIdeals_eq_empty_of_archimedean (irrational_unit_witness hpos hlt)
/-- Example `\label{ex:D(M)}`(6a) (`main.tex:1058-1060`): for irrational `α ∈ (0, 1/2)`,
`UnitIntervalPseudoMV (irrationalDyadicGroup α) 1` gives both closures of `irrationalMV α`. -/
theorem ex6_closures_irrational {α : ℝ} (hα : Irrational α) (hpos : 0 < α) (hlt : α < 1 / 2) :
    let D := UnitIntervalPseudoMV (irrationalDyadicGroup α) (irrationalDyadicUnit α)
    let s : D → D := divSquareRoot (isTwoDivisible_irrationalDyadicGroup α)
      (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)
    IsStrictSquareRootClosure s (mapHom (irrationalSpanToDyadic α)) ∧
      IsSquareRootClosure s (unitIntervalMapMVHom (irrationalSpanToDyadic α)) ∧
      Nonempty (MVEquiv (mvStrictSquareRootClosure (irrationalMV α)) D) ∧
      ¬ Function.Surjective (mapHom (irrationalSpanToDyadic α)) ∧
      ¬ Nonempty (MVEquiv (irrationalMV α) D) := by
  intro D s
  have ⟨hs, hcl, _, heq, hsqFn, hsurjFn⟩ := strictClosure_of_pow_two_bridge
    (MVEquiv.refl (irrationalMV α))
    (isStrongOrderUnit_sub_one (irrationalSpanGroup α) (irrationalSpanUnit α) rfl)
    (isStrongOrderUnit_sub_one (irrationalDyadicGroup α) (irrationalDyadicUnit α) rfl)
    (irrationalSpanToDyadic α)
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : irrationalDyadicGroup α → ℝ) h))
    (isTwoDivisible_irrationalDyadicGroup α) fun h ↦ by
      obtain ⟨d, hd, m, n, hval⟩ := (mem_irrationalDyadicGroup α).mp h.2
      obtain ⟨k, j, hj⟩ := exists_pow_two_nsmul_eq_intCast_of_mem_dyadicRat hd
      have hjR : (2 : ℝ) ^ k * (d : ℝ) = (j : ℝ) := by
        simpa [nsmul_eq_mul] using congrArg ((↑) : ℚ → ℝ) hj
      refine ⟨k + n, ⟨((2 ^ n * j : ℤ) : ℝ) + ((2 ^ k * m : ℤ) : ℝ) * α,
        (mem_irrationalSpanGroup α).mpr ⟨_, _, rfl⟩⟩, Subtype.ext ?_⟩
      change (2 ^ (k + n)) • h.1 = _; have : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      rw [nsmul_eq_mul, hval, val_irrationalSpanToDyadic]; push_cast; rw [pow_add]; field_simp
      linear_combination (2 : ℝ) ^ n * hjR
  have hnotHas := not_hasSquareRoot_irrationalMV hα hpos hlt
  exact ⟨hcl, hsqFn (booleanPrimeNormalIdeals_irrationalMV_eq_empty hpos hlt), heq,
    hsurjFn hnotHas, not_mvEquiv_unitInterval_of_not_hasSquareRoot hnotHas hs.isSquareRoot⟩
/-- Example `\label{ex:D(M)}`(6b) (`main.tex:1061`): for irrational `α, β ∈ (0, 1/2)`,
`irrationalMV α ≃ irrationalMV β` if and only if `α = β`. -/
theorem ex6_mvEquiv_irrationalMV_iff {α β : ℝ} (hα : Irrational α)
    (hα_mem : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ_mem : β ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Nonempty (MVEquiv (irrationalMV α) (irrationalMV β)) ↔ α = β := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨MVEquiv.refl _⟩⟩
  have _ := subArchimedean (irrationalSpanGroup α); have _ := subArchimedean (irrationalSpanGroup β)
  have _ := isArchimedeanLatticeGroup_of_archimedean (irrationalSpanGroup α)
  have _ := isArchimedeanLatticeGroup_of_archimedean (irrationalSpanGroup β)
  let E := liftUnitalEquiv (isStrongOrderUnit_sub_one _ (irrationalSpanUnit α) rfl)
    (isStrongOrderUnit_sub_one _ (irrationalSpanUnit β) rfl) <| pmvTrans (unitIntervalPMVToMVEquiv
      _ _) (pmvTrans (MVEquiv.equivPseudoMVEquiv e) (pmvSymm (unitIntervalPMVToMVEquiv _ _)))
  have hval {x y : ℝ} [IsArchimedeanLatticeGroup (irrationalSpanGroup x)]
      (E' : UnitalOrderAddMonoidIso (irrationalSpanGroup x) (irrationalSpanGroup y)
        (irrationalSpanUnit x) (irrationalSpanUnit y)) :
      (E' ⟨x, self_mem_irrationalSpanGroup x⟩).1 = x := by
    let incl (z : ℝ) : LatticeAddMonoidHom (irrationalSpanGroup z) ℝ :=
      ⟨(irrationalSpanGroup z).subtype, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    exact DFunLike.congr_fun
      ((IsArchimedeanLatticeGroup.existsUnique_latticeAddMonoidHom_real_of_pos
        (L := irrationalSpanGroup x) (e := irrationalSpanUnit x)
        (Subtype.coe_lt_coe.mp (by simp))).unique
        (y₁ := (incl y).comp E'.toUnitalLatticeAddMonoidHom.toLatticeAddMonoidHom) (y₂ := incl x)
        ⟨Subtype.coe_injective.comp (EquivLike.injective E'),
          by change (E' (irrationalSpanUnit x)).1 = 1; rw [E'.map_unit]; rfl⟩
        ⟨Subtype.coe_injective, rfl⟩) ⟨x, self_mem_irrationalSpanGroup x⟩
  obtain ⟨m₁, n₁, hm₁⟩ := (mem_irrationalSpanGroup β).mp
    ((hval E) ▸ (E ⟨α, self_mem_irrationalSpanGroup α⟩).2)
  obtain ⟨m₂, n₂, hm₂⟩ := (mem_irrationalSpanGroup α).mp
    ((hval E.symm) ▸ (E.symm ⟨β, self_mem_irrationalSpanGroup β⟩).2)
  have hn12 : n₁ * n₂ = 1 := by_contra fun hne ↦
    (irrational_iff_ne_rational α).mp hα (-m₁ - n₁ * m₂) (n₁ * n₂ - 1) (sub_ne_zero.mpr hne) (by
      rw [eq_div_iff (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hne)), mul_comm]
      push_cast; linear_combination -hm₁ - (n₁ : ℝ) * hm₂)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hn12 with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · simp only [Int.cast_one, one_mul] at hm₁
    have : (-1 : ℤ) < m₁ := by exact_mod_cast (by linarith [hα_mem.1, hβ_mem.2] : (-1 : ℝ) < m₁)
    have : m₁ < 1 := by exact_mod_cast (by linarith [hα_mem.2, hβ_mem.1] : (m₁ : ℝ) < 1)
    rcases (by omega : m₁ = 0) with rfl; simpa using hm₁
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hm₁
    have : (0 : ℤ) < m₁ := by exact_mod_cast (by linarith [hα_mem.1, hβ_mem.1] : (0 : ℝ) < m₁)
    have : m₁ < 1 := by exact_mod_cast (by linarith [hα_mem.2, hβ_mem.2] : (m₁ : ℝ) < 1)
    omega
/-- Ex. (6c): `{α ∈ (0, 1/2) | Irrational α}` is uncountable. -/
theorem ex6_uncountable_irrational_Ioo :
    ¬ Set.Countable {α : ℝ | α ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ Irrational α} := fun hcount ↦ by
  classical
  have hle : #(Set.Ioo (0 : ℝ) (1 / 2)) ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr
    ((hcount.union (Set.countable_range ((↑) : ℚ → ℝ))).mono fun α hα ↦
      if hirr : Irrational α then Or.inl ⟨hα, hirr⟩ else Or.inr (by simpa [Irrational] using hirr))
  rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1 / 2)] at hle
  exact (Cardinal.aleph0_lt_continuum.trans_le hle).false

-- ## Example 7: Finite Boolean Cubes
/-- Isomorphism `(Fin n → UnitIntervalPseudoMV ℤ 1) ≃ UnitIntervalPseudoMV (Fin n → ℤ) 1`. -/
def finiteCubeEquivUnitInterval (n : ℕ) :
    let _ : Fact ((0 : Fin n → ℤ) ≤ 1) := ⟨fun _ ↦ zero_le_one⟩
    MVEquiv (Fin n → UnitIntervalPseudoMV ℤ (1 : ℤ)) (UnitIntervalPseudoMV (Fin n → ℤ) 1) :=
  let _ : Fact ((0 : Fin n → ℤ) ≤ 1) := ⟨fun _ ↦ zero_le_one⟩
  ⟨⟨fun f ↦ ⟨(f · |>.val), (f · |>.val_nonneg), (f · |>.val_le_unit)⟩,
    fun x i ↦ ⟨x.val i, x.val_nonneg i, x.val_le_unit i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    ext (funext fun _ ↦ rfl), fun _ ↦ ext (funext fun _ ↦ rfl), fun _ _ ↦ ext (funext fun _ ↦ rfl)⟩
/-- Unital $\ell$-group inclusion `(Fin n → ℤ, 1) → (Fin n → dyadicRat, 1)`. -/
@[expose] def piIntToPiDyadic (n : ℕ) :
    UnitalLatticeAddMonoidHom (Fin n → ℤ) (Fin n → dyadicRat) 1 1 :=
  ⟨LatticeAddMonoidHom.ofMapSup
    ⟨⟨fun g i ↦ ⟨(g i : ℚ), intCast_mem_dyadicRat _⟩, funext fun _ ↦ Subtype.ext Int.cast_zero⟩,
      fun _ _ ↦ funext fun _ ↦ Subtype.ext (Int.cast_add _ _)⟩
    (fun _ _ ↦ funext fun _ ↦ Subtype.ext (Monotone.map_sup (fun _ _ ↦ Int.cast_le.mpr) _ _)),
    funext fun _ ↦ Subtype.ext Int.cast_one⟩
/-- Coordinate value of `piIntToPiDyadic n g i`. -/
@[simp, grind =] lemma apply_piIntToPiDyadic (n : ℕ) (g : Fin n → ℤ) (i : Fin n) :
    (piIntToPiDyadic n g i).1 = (g i : ℚ) := rfl
/-- Example `\label{ex:D(M)}`(7) (`main.tex:1063`): for `M = (Fin n → UnitIntervalPseudoMV ℤ 1)`,
`D(M) = M`, `C(M) ≃ UnitIntervalPseudoMV (Fin n → dyadicRat) 1`, and `M ≇ C(M)` when `1 ≤ n`. -/
theorem ex7_closures_finiteCube (n : ℕ) :
    let _ : Fact ((0 : Fin n → ℤ) ≤ 1) := ⟨fun _ ↦ zero_le_one⟩
    let _ : Fact ((0 : Fin n → dyadicRat) ≤ 1) := ⟨fun _ ↦ Subtype.coe_le_coe.mp zero_le_one⟩
    let M := Fin n → UnitIntervalPseudoMV ℤ (1 : ℤ)
    let D := UnitIntervalPseudoMV (Fin n → dyadicRat) 1
    let hdiv : IsTwoDivisible (Fin n → dyadicRat) := fun f ↦
      ⟨(isTwoDivisible_dyadicRat.half <| f ·),
        funext (isTwoDivisible_dyadicRat.two_nsmul_half <| f ·)⟩
    let s : D → D := divSquareRoot hdiv (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)
    IsSquareRootClosure (id : M → M) (MVHom.id M) ∧
      IsStrictSquareRootClosure s (mapHom (piIntToPiDyadic n)) ∧
      (∃ j : MVHom M D, @IsStrictSquareRootClosure M D (MVAlgebra.toPseudoMVAlgebra M)
          (MVAlgebra.toPseudoMVAlgebra D) s j.toPseudoMVHom) ∧
      Nonempty (MVEquiv (mvStrictSquareRootClosure M) D) ∧ (1 ≤ n → ¬ Nonempty (MVEquiv M D)) := by
  intro _ _ M D hdiv s
  have hbool : @IsBooleanPseudoMV M (MVAlgebra.toPseudoMVAlgebra M) := fun f ↦ by
    let _ : PseudoMVAlgebra M := MVAlgebra.toPseudoMVAlgebra M; rw [isBooleanElement_iff]
    exact funext fun i ↦ ext <| by
      have := (f i).val_nonneg; have := (f i).val_le_unit
      change ((f i).val + (f i).val) ⊓ 1 = (f i).val; omega
  have ⟨hs, hcl_pi, hclMV, heq, _, _⟩ := strictClosure_of_pow_two_bridge
    (finiteCubeEquivUnitInterval n)
    (Order.IsStrongOrderUnit.pi_of_finite fun _ ↦ Order.isStrongOrderUnit_one_int)
    (Order.IsStrongOrderUnit.pi_of_finite fun _ ↦ isStrongOrderUnit_one_dyadicRat)
    (piIntToPiDyadic n) (fun _ _ hab ↦ funext fun i ↦
      Int.cast_injective (congrArg (Subtype.val : dyadicRat → ℚ) (congrFun hab i)))
    hdiv fun h ↦ by
      choose k m hm using fun i ↦ exists_pow_two_nsmul_eq_intCast_of_mem_dyadicRat (h i).2
      let K := Finset.univ.sup k
      exact ⟨K, fun i ↦ (2 ^ (K - k i) * m i : ℤ), funext fun i ↦ Subtype.ext (by
        have he := pow_two_add_nsmul_eq (b := K - k i) (hm i)
        rw [Nat.add_sub_of_le (Finset.le_sup (Finset.mem_univ i))] at he; exact he)⟩
  refine ⟨isSquareRootClosure_id_of_isBoolean hbool, hcl_pi, ⟨_, hclMV⟩, heq, fun hn ⟨eqv⟩ ↦ ?_⟩
  have _ : Nontrivial M := ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦
    absurd (congrArg (fun x : M ↦ (x ⟨0, hn⟩).val) h) (by decide)⟩⟩
  exact not_mvEquiv_unitInterval_of_isBoolean hbool hs ⟨eqv⟩

-- ## Example 8: Arbitrary Boolean Algebras
/-- Locally constant integer-valued functions on `StoneSpectrum B`. -/
abbrev StoneIntGroup (B : Type u) [BooleanAlgebra B] : Type u :=
  LocallyConstant (StoneSpectrum B) ℤ
/-- Locally constant dyadic-valued functions on `StoneSpectrum B`. -/
abbrev StoneDyadicGroup (B : Type u) [BooleanAlgebra B] : Type u :=
  LocallyConstant (StoneSpectrum B) dyadicRat
section StoneExample
/-- Pointwise `Lattice` instance on `LocallyConstant (StoneSpectrum B) A`. -/
local instance instLatticeLocallyConstantStone {B : Type u} {A : Type v} [BooleanAlgebra B]
    [Lattice A] : Lattice (LocallyConstant (StoneSpectrum B) A) where
  le f g := ∀ U, f U ≤ g U; le_refl _ _ := _root_.le_rfl
  le_trans _ _ _ h1 h2 U := _root_.le_trans (h1 U) (h2 U)
  le_antisymm _ _ h1 h2 := LocallyConstant.ext fun U ↦ _root_.le_antisymm (h1 U) (h2 U)
  sup f g := ⟨f ⊔ g, f.isLocallyConstant.comp₂ g.isLocallyConstant (· ⊔ ·)⟩
  le_sup_left _ _ _ := _root_.le_sup_left; le_sup_right _ _ _ := _root_.le_sup_right
  sup_le _ _ _ h1 h2 U := _root_.sup_le (h1 U) (h2 U)
  inf f g := ⟨f ⊓ g, f.isLocallyConstant.comp₂ g.isLocallyConstant (· ⊓ ·)⟩
  inf_le_left _ _ _ := _root_.inf_le_left; inf_le_right _ _ _ := _root_.inf_le_right
  le_inf _ _ _ h1 h2 U := _root_.le_inf (h1 U) (h2 U)
/-- Pointwise `IsOrderedAddMonoid` instance on `LocallyConstant (StoneSpectrum B) A`. -/
local instance instIsOrderedAddMonoidLocallyConstantStone {B : Type u} {A : Type v}
    [BooleanAlgebra B] [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] :
    IsOrderedAddMonoid (LocallyConstant (StoneSpectrum B) A) where
  add_le_add_left _ _ h c U := _root_.add_le_add_left (h U) (c U)
/-- Nonnegativity fact `0 ≤ 1` in `StoneIntGroup B`. -/
local instance instFactZeroLeOneStoneInt {B : Type u} [BooleanAlgebra B] :
    Fact ((0 : StoneIntGroup B) ≤ 1) := ⟨fun _ ↦ zero_le_one⟩
/-- Nonnegativity fact `0 ≤ 1` in `StoneDyadicGroup B`. -/
local instance instFactZeroLeOneStoneDyadic {B : Type u} [BooleanAlgebra B] :
    Fact ((0 : StoneDyadicGroup B) ≤ 1) := ⟨fun _ ↦ Subtype.coe_le_coe.mp zero_le_one⟩
/-- Characteristic indicator function `χ_{a}` of the basic clopen `StoneSpectrum.basicSet a`. -/
@[expose] noncomputable def stoneChar (B : Type u) [BooleanAlgebra B] (a : B) :
    StoneIntGroup B where
  toFun U := by classical exact if a ∈ U then 1 else 0
  isLocallyConstant := (IsLocallyConstant.iff_exists_open _).mpr fun U ↦ by
    classical by_cases ha : a ∈ U
    exacts [⟨_, StoneSpectrum.isOpen_basicSet a, ha, fun _ hV ↦ by
        simp [ha, StoneSpectrum.mem_basicSet.mp hV]⟩,
      ⟨_, (StoneSpectrum.isClopen_basicSet a).isClosed.isOpen_compl, ha, fun _ hV ↦ by
        simp [ha, StoneSpectrum.mem_basicSet.not.mp hV]⟩]
/-- Pointwise evaluation of `stoneChar B a`. -/
@[simp, grind =] lemma stoneChar_apply {B : Type u} [BooleanAlgebra B] (a : B)
    (U : StoneSpectrum B) :
    stoneChar B a U = @ite ℤ (a ∈ U) (Classical.propDecidable _) 1 0 := rfl
/-- `StoneIntGroup B` is generated as an `AddSubgroup` by `{stoneChar B a | a : B}`. -/
theorem stoneIntGroup_eq_span (B : Type u) [BooleanAlgebra B] :
    AddSubgroup.closure (Set.range (stoneChar B)) = ⊤ := by
  rw [eq_top_iff]; intro f _; classical
  let S := f.range_finite.toFinset
  let a (z : ℤ) : B := (StoneSpectrum.clopensOrderIso B).symm
    ⟨f ⁻¹' {z}, f.isLocallyConstant.isClopen_fiber z⟩
  suffices h : f = ∑ z ∈ S, z • stoneChar B (a z) from
    h ▸ AddSubgroup.sum_mem (AddSubgroup.closure _) fun z _ ↦
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨a z, rfl⟩)) z
  refine LocallyConstant.ext fun U ↦ ?_
  rw [show (∑ z ∈ S, z • stoneChar B (a z)) U = ∑ z ∈ S, (z • stoneChar B (a z)) U
    from map_sum (⟨⟨fun f : StoneIntGroup B ↦ f U, rfl⟩, fun _ _ ↦ rfl⟩ :
      StoneIntGroup B →+ ℤ) _ S]
  rw [Finset.sum_congr rfl fun z _ ↦ show (z • stoneChar B (a z)) U =
      if z = f U then f U else 0 by
      have hiff : a z ∈ U ↔ f U = z := StoneSpectrum.mem_clopensOrderIso_symm_iff
      rw [LocallyConstant.smul_apply, stoneChar_apply, zsmul_eq_mul]
      by_cases hz : f U = z <;> simp [hz, hiff, Ne.symm],
    Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦
      absurd (f.range_finite.mem_toFinset.mpr ⟨U, rfl⟩) h]
/-- Canonical MV-algebra isomorphism `B ≃ UnitIntervalPseudoMV (StoneIntGroup B) 1`. -/
noncomputable def stoneBoolEquivUnitInterval (B : Type u) [BooleanAlgebra B] :
    @MVEquiv B (UnitIntervalPseudoMV (StoneIntGroup B) 1)
      (BooleanAlgebra.toMVAlgebra B) UnitIntervalPseudoMV.instMVAlgebra := by
  classical let _ : MVAlgebra B := BooleanAlgebra.toMVAlgebra B
  exact {
    toFun := fun a ↦ ⟨stoneChar B a,
      fun _ ↦ by change (0 : ℤ) ≤ _; rw [stoneChar_apply]; split_ifs <;> decide,
      fun _ ↦ by change _ ≤ (1 : ℤ); rw [stoneChar_apply]; split_ifs <;> decide⟩
    invFun := fun x ↦ (StoneSpectrum.clopensOrderIso B).symm
      ⟨x.val ⁻¹' {1}, x.val.isLocallyConstant.isClopen_fiber 1⟩
    left_inv := fun a ↦ (StoneSpectrum.clopensOrderIso B).symm_apply_eq.mpr <|
      TopologicalSpace.Clopens.ext <| Set.ext fun U ↦ by
        change stoneChar B a U = 1 ↔ a ∈ U; rw [stoneChar_apply]; split_ifs <;> simp [*]
    right_inv := fun x ↦ ext <| LocallyConstant.ext fun U ↦ by
      have hiff : (StoneSpectrum.clopensOrderIso B).symm
          ⟨x.val ⁻¹' {1}, x.val.isLocallyConstant.isClopen_fiber 1⟩ ∈ U ↔ x.val U = 1 :=
        StoneSpectrum.mem_clopensOrderIso_symm_iff
      have h0 : (0 : ℤ) ≤ _ := x.val_nonneg U; have h1 : _ ≤ (1 : ℤ) := x.val_le_unit U
      change stoneChar B _ U = x.val U; rw [stoneChar_apply]; split_ifs with h
      exacts [(hiff.mp h).symm, by have : x.val U ≠ 1 := mt hiff.mpr h; omega]
    map_mvZero' := ext <| LocallyConstant.ext fun U ↦ by
      change stoneChar B ⊥ U = 0; simp [StoneSpectrum.bot_notMem U]
    map_mvNeg' := fun a ↦ ext <| LocallyConstant.ext fun U ↦ by
      change stoneChar B aᶜ U = 1 - stoneChar B a U
      simp only [stoneChar_apply, StoneSpectrum.compl_mem_iff]; by_cases ha : a ∈ U <;> simp [ha]
    map_mvAdd' := fun a b ↦ ext <| LocallyConstant.ext fun U ↦ by
      change stoneChar B (a ⊔ b) U = min (_ + _) 1
      simp only [stoneChar_apply, StoneSpectrum.sup_mem_iff]
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp [ha, hb] }
/-- `StoneDyadicGroup B` is $2$-divisible. -/
theorem isTwoDivisible_stoneDyadicGroup (B : Type u) [BooleanAlgebra B] :
    IsTwoDivisible (StoneDyadicGroup B) := fun f ↦
  ⟨⟨fun U ↦ isTwoDivisible_dyadicRat.half (f U),
      f.isLocallyConstant.comp isTwoDivisible_dyadicRat.half⟩,
    LocallyConstant.ext fun U ↦
      (LocallyConstant.smul_apply 2 _ U).trans (isTwoDivisible_dyadicRat.two_nsmul_half _)⟩
/-- Canonical unital $\ell$-group inclusion `StoneIntGroup B → StoneDyadicGroup B`. -/
@[expose] def stoneIntToDyadic (B : Type u) [BooleanAlgebra B] :
    UnitalLatticeAddMonoidHom (StoneIntGroup B) (StoneDyadicGroup B) 1 1 where
  toLatticeAddMonoidHom := LatticeAddMonoidHom.ofMapSup
    ⟨⟨fun f ↦ ⟨fun U ↦ ⟨(f U : ℚ), intCast_mem_dyadicRat (f U)⟩,
        f.isLocallyConstant.comp (fun z : ℤ ↦ (⟨(z : ℚ), intCast_mem_dyadicRat z⟩ : dyadicRat))⟩,
      LocallyConstant.ext fun _ ↦ Subtype.ext Int.cast_zero⟩,
      fun _ _ ↦ LocallyConstant.ext fun _ ↦ Subtype.ext (Int.cast_add _ _)⟩
    (fun _ _ ↦ LocallyConstant.ext fun _ ↦
      Subtype.ext (Monotone.map_sup (fun _ _ ↦ Int.cast_le.mpr) _ _))
  map_unit' := LocallyConstant.ext fun _ ↦ Subtype.ext rfl
/-- Pointwise rational value of `stoneIntToDyadic B f`. -/
@[simp, grind =] lemma toFun_stoneIntToDyadic {B : Type u} [BooleanAlgebra B]
    (f : StoneIntGroup B) (U : StoneSpectrum B) :
    (stoneIntToDyadic B f U).1 = (f U : ℚ) := rfl
/-- Every `h : StoneDyadicGroup B` satisfies `(2 ^ k) • h = stoneIntToDyadic B g`. -/
theorem exists_pow_two_nsmul_eq_stoneIntToDyadic {B : Type u} [BooleanAlgebra B]
    (h : StoneDyadicGroup B) :
    ∃ (k : ℕ) (g : StoneIntGroup B), (2 ^ k) • h = stoneIntToDyadic B g := by
  classical
  let exp (q : dyadicRat) := (exists_pow_two_nsmul_eq_intCast_of_mem_dyadicRat q.2).choose
  let K := h.range_finite.toFinset.sup exp
  let g : StoneIntGroup B := ⟨fun U ↦ (((2 ^ K) • h) U).1.num,
    ((2 ^ K) • h).isLocallyConstant.comp fun d ↦ d.1.num⟩
  refine ⟨K, g, LocallyConstant.ext fun U ↦ Subtype.ext ?_⟩
  obtain ⟨m, hm⟩ := (exists_pow_two_nsmul_eq_intCast_of_mem_dyadicRat (h U).2).choose_spec
  have he := pow_two_add_nsmul_eq (b := K - exp (h U)) hm
  rw [Nat.add_sub_of_le (Finset.le_sup (f := exp)
    (h.range_finite.mem_toFinset.mpr ⟨U, rfl⟩))] at he
  rw [toFun_stoneIntToDyadic]
  change (((2 ^ K) • h) U).1 = ((((2 ^ K) • h) U).1.num : ℚ)
  rw [show (((2 ^ K) • h) U).1 = _ from he, Rat.num_intCast]
private theorem isStrongOrderUnit_one_stoneConst {B : Type u} {A : Type v} [BooleanAlgebra B]
    [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [One A]
    (hu : Order.IsStrongOrderUnit (1 : A)) :
    Order.IsStrongOrderUnit (1 : LocallyConstant (StoneSpectrum B) A) :=
  ⟨fun U ↦ hu.nonneg, fun g ↦ by
    classical let n (a : A) := (hu.2 a).choose
    exact ⟨g.range_finite.toFinset.sup n, fun U ↦ (hu.2 (g U)).choose_spec.trans
      (nsmul_le_nsmul_left hu.nonneg (Finset.le_sup (f := n)
        (g.range_finite.mem_toFinset.mpr ⟨U, rfl⟩)))⟩⟩
/-- Example `\label{ex:D(M)}`(8) (`main.tex:1065`): `B ≃ UnitIntervalPseudoMV (StoneIntGroup B) 1`
has `D(B) = B` and `C(B) ≃ UnitIntervalPseudoMV (StoneDyadicGroup B) 1` (`[Nontrivial B]`). -/
theorem ex8_closures_booleanAlgebra (B : Type u) [BooleanAlgebra B] :
    let _ : MVAlgebra B := BooleanAlgebra.toMVAlgebra B
    let M := UnitIntervalPseudoMV (StoneIntGroup B) 1
    let D := UnitIntervalPseudoMV (StoneDyadicGroup B) 1
    let s : D → D := divSquareRoot (isTwoDivisible_stoneDyadicGroup B)
      (AddSubgroup.mem_center_iff.mpr fun _ ↦ add_comm _ _)
    IsSquareRootClosure (id : M → M) (MVHom.id M) ∧ IsSquareRootClosure (id : B → B) (MVHom.id B) ∧
      IsStrictSquareRootClosure s (mapHom (stoneIntToDyadic B)) ∧
      Nonempty (MVEquiv (mvStrictSquareRootClosure B) D) ∧
      (Nontrivial B → ¬ Nonempty (MVEquiv M D) ∧ ¬ Nonempty (MVEquiv B D)) := by
  intro _ M D s; classical
  let _ : PseudoMVAlgebra B := MVAlgebra.toPseudoMVAlgebra B
  have hboolB : @IsBooleanPseudoMV B _ := fun x ↦ (isBooleanElement_iff x).mpr (sup_idem x)
  have hboolM : @IsBooleanPseudoMV M _ := (@IsBooleanPseudoMV.iff_of_equiv B M _
    (@MVAlgebra.toPseudoMVAlgebra M _)
    (MVEquiv.equivPseudoMVEquiv (stoneBoolEquivUnitInterval B))).mp hboolB
  have ⟨hs, hcl, _, heq, _, _⟩ := strictClosure_of_pow_two_bridge (stoneBoolEquivUnitInterval B)
    (isStrongOrderUnit_one_stoneConst Order.isStrongOrderUnit_one_int)
    (isStrongOrderUnit_one_stoneConst isStrongOrderUnit_one_dyadicRat) (stoneIntToDyadic B)
    (fun _ _ h ↦ LocallyConstant.ext fun U ↦ Int.cast_injective
      (congrArg (fun g : StoneDyadicGroup B ↦ (g U).1) h))
    (isTwoDivisible_stoneDyadicGroup B) exists_pow_two_nsmul_eq_stoneIntToDyadic
  refine ⟨isSquareRootClosure_id_of_isBoolean hboolM, isSquareRootClosure_id_of_isBoolean hboolB,
    hcl, heq, fun _ ↦ ?_⟩
  let _ : Nontrivial M := ⟨⟨(stoneBoolEquivUnitInterval B) ⊥, (stoneBoolEquivUnitInterval B) ⊤,
    fun h ↦ bot_ne_top ((stoneBoolEquivUnitInterval B).injective h)⟩⟩
  exact ⟨not_mvEquiv_unitInterval_of_isBoolean hboolM hs,
    not_mvEquiv_unitInterval_of_isBoolean hboolB hs⟩
end StoneExample
-- ## Example 9: Finite Products

private def piPseudoMVEquiv {κ : Type*} {A B : κ → Type*} [∀ k, PseudoMVAlgebra (A k)]
    [∀ k, PseudoMVAlgebra (B k)] (e : ∀ k, PseudoMVEquiv (A k) (B k)) :
    PseudoMVEquiv (∀ k, A k) (∀ k, B k) :=
  ⟨⟨⟨fun f k ↦ e k (f k), fun f k ↦ (e k).symm (f k), fun _ ↦ funext fun k ↦
    (e k).symm_apply_apply _, fun _ ↦ funext fun k ↦ (e k).apply_symm_apply _⟩,
    fun _ _ ↦ funext fun k ↦ map_add (e k) _ _⟩,
    fun _ ↦ funext fun k ↦ map_pNegL (e k) _, fun _ ↦ funext fun k ↦ map_pNegR (e k) _⟩
/-- Ex. (9) (`main.tex:1067`): `C(∏ i, M i) ≃ ∏ i, C(M i)` for finite products. -/
noncomputable def ex9_mvStrictSquareRootClosurePiEquiv (n : ℕ) (M : Fin n → Type u)
    [∀ i, MVAlgebra (M i)] :
    MVEquiv (mvStrictSquareRootClosure (∀ i, M i)) (∀ i, mvStrictSquareRootClosure (M i)) := by
  let iM i := MVAlgebra.toPseudoMVAlgebra (M i); let iPi1 := @Pi.instPseudoMVAlgebraPi _ M iM
  let iPi2 := @MVAlgebra.toPseudoMVAlgebra (∀ i, M i) MVAlgebra.instMVAlgebraPi
  let iC i := instPseudoMVAlgebraMVStrictSquareRootClosure (M i)
  let iCMV i := instMVAlgebraMVStrictSquareRootClosure (M i)
  let iCPi1 := @Pi.instPseudoMVAlgebraPi (Fin n) _ iC
  let eMid := @IsStrictSquareRootClosure.equiv _ _ _ iPi2
    (instPseudoMVAlgebraMVStrictSquareRootClosure _) iCPi1 _ _ _ _
    (isStrictSquareRootClosure_mvStrictSquareRootClosure (∀ i, M i))
    (@IsStrictSquareRootClosure.of_equiv_left _ _ _ iPi2 iPi1 iCPi1 _
      (idPseudoMVEquiv iPi2 iPi1 (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
      (let _ := iC; let _ := iPi1; PseudoMVHom.pi fun i ↦
        pmvComp (mvStrictSquareRootClosureHom (M i)) (@PseudoMVHom.proj (Fin n) M iM i))
      (@strictSquareRootClosure_pi_of_finite (Fin n) _ M _ iM iC
        (fun _ _ _ ↦ MVAlgebra.mvAdd_comm _ _) (fun i ↦ mvStrictSquareRootClosureRoot (M i))
        (fun i ↦ mvStrictSquareRootClosureHom (M i))
        (fun i ↦ isStrictSquareRootClosure_mvStrictSquareRootClosure (M i))))
  let _ := instMVAlgebraMVStrictSquareRootClosure (∀ i, M i)
  let _ := @MVAlgebra.instMVAlgebraPi (Fin n) _ iCMV
  exact MVEquiv.equivPseudoMVEquiv.symm (pmvTrans (pmvSymm (mvStrictClosureEquiv (∀ i, M i)))
    (pmvTrans eMid (pmvTrans (@piPseudoMVEquiv (Fin n) _ _ iC
      (fun i ↦ @MVAlgebra.toPseudoMVAlgebra _ (iCMV i)) (fun k ↦ mvStrictClosureEquiv (M k)))
      (idPseudoMVEquiv _ (@MVAlgebra.toPseudoMVAlgebra _ (@MVAlgebra.instMVAlgebraPi (Fin n) _
        iCMV)) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)))))

end Papers.arxiv_2306_06114
