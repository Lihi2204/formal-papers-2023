module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuliy Baryshnikov, Joseph Root, "A
   Topological Proof of The Gibbard-Satterthwaite Theorem", arXiv:2309.03123 (v1),
   https://arxiv.org/abs/2309.03123v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03123.SubspaceArrangement
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

import PaperLib.AlgebraicTopology.SimplicialComplex.OpenNerveHomotopy.OpenConvex
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Cycle Orientations, Homology Generators, and Induced Outcome Pairing

Formalizes Sections 4.2–4.3 (`main.tex:280-310, 319-331`) of Yuliy Baryshnikov and Joseph Root,
*A Topological Proof of the Gibbard-Satterthwaite Theorem* (`arXiv:2309.03123v1`), under standard
Lean axioms.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2309_03123

open AbstractSimplicialComplex PreAbstractSimplicialComplex SocialChoice CategoryTheory Limits
open PaperLib.AbstractSimplicialComplex TauCeti

private abbrev homF (q : ℕ) :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)
private abbrev homZ (q : ℕ) (X : Type) [TopologicalSpace X] := (homF q).obj (TopCat.of X)
private abbrev homZMap (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : homZ q X ⟶ homZ q Y := (homF q).map (TopCat.ofHom f)
private abbrev cohomZ (q : ℕ) (X : Type) [TopologicalSpace X] :=
  (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) q
private abbrev kronZ (q : ℕ) (X : Type) [TopologicalSpace X] :=
  (TopCat.of X).singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ q
private abbrev SMap {ι κ : Type*} [DecidableEq κ]
    (K : AbstractSimplicialComplex ι) (L : AbstractSimplicialComplex κ) :=
  SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex
private abbrev stdB := standardSuccSimplexBoundary
private abbrev cycleEquiv {n : ℕ} (hn : 3 ≤ n) : Fin (n - 2 + 2) ≃ Fin n := finCongr (by omega)
private lemma homZMap_smap_comp {ι κ μ : Type} [DecidableEq κ] [DecidableEq μ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {M : AbstractSimplicialComplex μ} (f : SMap K L) (g : SMap L M) (q : ℕ) :
    homZMap q (g.comp f).realizationMap =
      homZMap q f.realizationMap ≫ homZMap q g.realizationMap := by
  change (homF q).map (TopCat.ofHom (g.comp f).realizationMap) = _
  rw [← (homF q).map_comp, SimplicialMap.realizationMap_comp]; rfl
private lemma mem_iInter₂_image {α β X : Type*} [DecidableEq β] {s : Finset α} {f : α → β}
    {U : β → Set X} {x : X} : (x ∈ ⋂ b ∈ s.image f, U b) ↔ ∀ a ∈ s, x ∈ U (f a) := by simp
private lemma bijective_zsmul_map_of_isIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {q : ℕ} (f : C(X, Y)) [IsIso (homZMap q f)] {x : homZ q X}
    (hx : Function.Bijective (fun r : ℤ ↦ r • x)) :
    Function.Bijective (fun r : ℤ ↦ r • homZMap q f x) :=
  let e := (asIso (homZMap q f)).toLinearEquiv
  (show _ = e ∘ (fun r : ℤ ↦ r • x) from funext fun r ↦ (map_zsmul e r x).symm) ▸
    e.bijective.comp hx

/-! ### 1. Cycle Graph Edges and Orientations (`main.tex:282, 290-293, 298`) -/

/-- `m`-th ordered edge of the unoriented `n`-cycle `g^∘` (`3 ≤ n`) (`main.tex:282`). -/
def cycleEdge {n : ℕ} (hn : 3 ≤ n) (m : Fin n) : OrderedPair n :=
  if hm : (m : ℕ) + 1 < n then ⟨(m, ⟨(m : ℕ) + 1, hm⟩), by change (m : ℕ) < (m : ℕ) + 1; omega⟩
  else ⟨(⟨0, by omega⟩, ⟨n - 1, by omega⟩), by change 0 < n - 1; omega⟩
theorem cycleEdge_def {n : ℕ} (hn : 3 ≤ n) (m : Fin n) : cycleEdge hn m =
    if hm : (m : ℕ) + 1 < n then ⟨(m, ⟨(m : ℕ) + 1, hm⟩), by change (m : ℕ) < (m : ℕ) + 1; omega⟩
    else ⟨(⟨0, by omega⟩, ⟨n - 1, by omega⟩), by change 0 < n - 1; omega⟩ := by rfl
@[simp] theorem cycleEdge_of_succ_lt {n : ℕ} (hn : 3 ≤ n) {m : Fin n} (hm : (m : ℕ) + 1 < n) :
    cycleEdge hn m = ⟨(m, ⟨(m : ℕ) + 1, hm⟩), by change (m : ℕ) < (m : ℕ) + 1; omega⟩ := by
  rw [cycleEdge_def]; split_ifs; rfl
@[simp] theorem cycleEdge_of_not_succ_lt {n : ℕ} (hn : 3 ≤ n) {m : Fin n}
    (hm : ¬ ((m : ℕ) + 1 < n)) : cycleEdge hn m =
      ⟨(⟨0, by omega⟩, ⟨n - 1, by omega⟩), by change 0 < n - 1; omega⟩ := by
  rw [cycleEdge_def]; split_ifs; rfl
theorem cycleEdge_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (cycleEdge hn) := by
  intro a b h; have := a.isLt; have := b.isLt
  by_cases ha : (a : ℕ) + 1 < n <;> by_cases hb : (b : ℕ) + 1 < n <;>
    simp only [cycleEdge, ha, hb, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq,
      Fin.ext_iff] at h <;> exact Fin.ext (by omega)
/-- Cyclic successor `m ↦ (m + 1) mod n` on `Fin n` (`3 ≤ n`). -/
def cycleStep {n : ℕ} (hn : 3 ≤ n) (m : Fin n) : Fin n :=
  if hm : (m : ℕ) + 1 < n then ⟨(m : ℕ) + 1, hm⟩ else ⟨0, by omega⟩
theorem cycleStep_def {n : ℕ} (hn : 3 ≤ n) (m : Fin n) : cycleStep hn m =
    if hm : (m : ℕ) + 1 < n then ⟨(m : ℕ) + 1, hm⟩ else ⟨0, by omega⟩ := by rfl
@[simp] theorem cycleStep_of_succ_lt {n : ℕ} (hn : 3 ≤ n) {m : Fin n} (hm : (m : ℕ) + 1 < n) :
    cycleStep hn m = ⟨(m : ℕ) + 1, hm⟩ := by rw [cycleStep_def]; split_ifs; rfl
@[simp] theorem cycleStep_of_not_succ_lt {n : ℕ} (hn : 3 ≤ n) {m : Fin n}
    (hm : ¬ ((m : ℕ) + 1 < n)) : cycleStep hn m = ⟨0, by omega⟩ := by
  rw [cycleStep_def]; split_ifs; rfl
theorem cycleStep_bijective {n : ℕ} (hn : 3 ≤ n) : Function.Bijective (cycleStep hn) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ ?_, rfl⟩
  have := a.isLt; have := b.isLt
  by_cases ha : (a : ℕ) + 1 < n <;> by_cases hb : (b : ℕ) + 1 < n <;>
    simp only [cycleStep, ha, hb, ↓reduceDIte, Fin.ext_iff] at h <;> exact Fin.ext (by omega)
/-- Orientation of the `n` edges of `g^∘` (`main.tex:282`). -/
abbrev CycleOrientation (n : ℕ) : Type := Fin n → Bool
/-- Forward cyclic orientation `0 ≻ 1 ≻ ⋯ ≻ n - 1 ≻ 0` (`main.tex:293`). -/
def forwardCycle (n : ℕ) : CycleOrientation n := fun m ↦ decide ((m : ℕ) + 1 < n)
theorem forwardCycle_def (n : ℕ) :
    forwardCycle n = fun m : Fin n ↦ decide ((m : ℕ) + 1 < n) := by rfl
@[simp] theorem forwardCycle_apply (n : ℕ) (m : Fin n) :
    forwardCycle n m = decide ((m : ℕ) + 1 < n) := by rfl
/-- Reverse cyclic orientation `0 ≺ 1 ≺ ⋯ ≺ n - 1 ≺ 0`. -/
def reverseCycle (n : ℕ) : CycleOrientation n := fun m ↦ !forwardCycle n m
theorem reverseCycle_def (n : ℕ) : reverseCycle n = fun m ↦ !forwardCycle n m := by rfl
@[simp] theorem reverseCycle_apply (n : ℕ) (m : Fin n) :
    reverseCycle n m = !decide ((m : ℕ) + 1 < n) := by rfl
/-- Orientation `g` is an oriented cycle when it equals `forwardCycle n` or `reverseCycle n`. -/
def IsOrientedCycle {n : ℕ} (g : CycleOrientation n) : Prop :=
  g = forwardCycle n ∨ g = reverseCycle n
theorem isOrientedCycle_def {n : ℕ} (g : CycleOrientation n) :
    IsOrientedCycle g ↔ g = forwardCycle n ∨ g = reverseCycle n := Iff.rfl
@[simp] theorem isOrientedCycle_iff {n : ℕ} {g : CycleOrientation n} :
    IsOrientedCycle g ↔ g = forwardCycle n ∨ g = reverseCycle n := Iff.rfl
theorem isOrientedCycle_forwardCycle (n : ℕ) : IsOrientedCycle (forwardCycle n) := Or.inl rfl
theorem isOrientedCycle_reverseCycle (n : ℕ) : IsOrientedCycle (reverseCycle n) := Or.inr rfl
/-- An orientation `g` is acyclic when it is not an oriented cycle (`main.tex:293`). -/
def IsAcyclicOrientation {n : ℕ} (g : CycleOrientation n) : Prop := ¬ IsOrientedCycle g
theorem isAcyclicOrientation_def {n : ℕ} (g : CycleOrientation n) :
    IsAcyclicOrientation g ↔ ¬ IsOrientedCycle g := Iff.rfl
@[simp] theorem isAcyclicOrientation_iff {n : ℕ} {g : CycleOrientation n} :
    IsAcyclicOrientation g ↔ g ≠ forwardCycle n ∧ g ≠ reverseCycle n := not_or
/-- Uniform comparison description of `prefCoverSet (cycleEdge hn m, g m)`. -/
theorem mem_prefCoverSet_cycleEdge_iff {n : ℕ} (hn : 3 ≤ n) (g : CycleOrientation n)
    (m : Fin n) (P : LinearPreference (Fin n)) : P ∈ prefCoverSet (cycleEdge hn m, g m) ↔
      if g m = forwardCycle n m then P.rel m (cycleStep hn m) else P.rel (cycleStep hn m) m := by
  rcases m with ⟨v, hv⟩; by_cases hm : v + 1 < n
  · cases g ⟨v, hv⟩ <;> simp [cycleEdge, cycleStep, forwardCycle, hm]
  · obtain rfl : v = n - 1 := by omega
    cases g ⟨n - 1, hv⟩ <;> simp [cycleEdge, cycleStep, forwardCycle, hm]
private lemma not_forall_rel_cycle {n : ℕ} (hn : 3 ≤ n) (R : Fin n → Fin n → Prop)
    (htr : ∀ a b c, R a b → R b c → R a c) (hasy : ∀ a b, R a b → ¬ R b a)
    (h : ∀ m : Fin n, R m (cycleStep hn m)) : False := by
  have hc : ∀ t (ht : t < n), 1 ≤ t → R ⟨0, by omega⟩ ⟨t, ht⟩ := fun t ↦ by
    induction t with | zero => intros; omega | succ s ih =>
    intro hs _; have hs0 : R ⟨s, by omega⟩ ⟨s + 1, hs⟩ := by
      simpa [cycleStep, hs] using h ⟨s, by omega⟩
    rcases s with _ | _; exacts [hs0, htr _ _ _ (ih (by omega) (Nat.succ_pos _)) hs0]
  exact hasy _ _ (hc (n - 1) (by omega) (by omega))
    (by simpa [cycleStep, show ¬ (n - 1 + 1 < n) by omega] using h ⟨n - 1, by omega⟩)
/-- All `n` comparisons of `g` have a common preference iff `g` is acyclic (`main.tex:293`). -/
theorem nonempty_iInter_prefCoverSet_cycleEdge_iff {n : ℕ} (hn : 3 ≤ n) (g : CycleOrientation n) :
    (⋂ m : Fin n, prefCoverSet (cycleEdge hn m, g m)).Nonempty ↔ IsAcyclicOrientation g := by
  refine ⟨fun ⟨P, hP⟩ ↦ isAcyclicOrientation_iff.mpr ⟨fun hgf ↦ ?_, fun hgr ↦ ?_⟩, fun hg ↦ ?_⟩
  · subst hgf; exact not_forall_rel_cycle hn P.rel (fun _ _ _ ↦ P.trans) (fun _ _ ↦ P.asymm)
      fun m ↦ by simpa using (mem_prefCoverSet_cycleEdge_iff hn _ m P).mp (Set.mem_iInter.mp hP m)
  · subst hgr; exact not_forall_rel_cycle hn (fun a b ↦ P.rel b a) (fun _ _ _ h1 h2 ↦
      P.trans h2 h1) (fun _ _ ↦ P.asymm) fun m ↦ by
      simpa [show reverseCycle n m ≠ forwardCycle n m by simp] using
        (mem_prefCoverSet_cycleEdge_iff hn _ m P).mp (Set.mem_iInter.mp hP m)
  · obtain ⟨hgf, hgr⟩ := isAcyclicOrientation_iff.mp hg
    let k := (Finset.univ.filter fun m : Fin n ↦ g m = forwardCycle n m).card
    obtain ⟨m₁, hm₁⟩ := Function.ne_iff.mp hgf; obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hgr
    have hk_lt : k < n := (Finset.card_lt_card <| Finset.ssubset_univ_iff.mpr fun h ↦ hm₁
      (Finset.mem_filter.mp (Finset.eq_univ_iff_forall.mp h m₁)).2).trans_eq (Fintype.card_fin n)
    have hk_pos : 0 < k := Finset.card_pos.mpr ⟨m₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (by decide : ∀ {a b : Bool}, a ≠ !b → a = b) hm₀⟩⟩
    let w : Fin n → ℤ := fun m ↦ (if g m = forwardCycle n m then (n : ℤ) else 0) - k
    let S (t : ℕ) : ℤ := ∑ m ∈ Finset.range t, if hm : m < n then w ⟨m, hm⟩ else 0
    have hSn : S n = 0 := by
      have h0 : S n = ∑ m : Fin n, w m := (Fin.sum_univ_eq_sum_range _ n).symm.trans
        (Finset.sum_congr rfl fun m _ ↦ by simp [m.isLt])
      simp only [h0, w, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_fin]; change (k : ℤ) * n - n * k = 0; ring
    have hS_step (m : Fin n) : S (cycleStep hn m).1 - S m.1 = w m := by
      have h1 : S (m.1 + 1) = S m.1 + w m := by simp [S, Finset.sum_range_succ, m.isLt]
      by_cases hm : (m : ℕ) + 1 < n
      · simp [cycleStep_of_succ_lt hn hm, h1]
      · rw [cycleStep_of_not_succ_lt hn hm, show S 0 = 0 from Finset.sum_empty]
        linarith [hSn, (show m.1 + 1 = n by have := m.isLt; omega) ▸ h1]
    let rk (i : Fin n) : ℕ := ((n : ℤ) * (S i.1 + (n * n : ℤ)) + (i : ℕ)).toNat
    have hcoe (i : Fin n) : ((rk i : ℕ) : ℤ) = (n : ℤ) * (S i.1 + (n * n : ℤ)) + (i : ℕ) :=
      Int.toNat_of_nonneg <| by
        have hg := Finset.card_nsmul_le_sum (Finset.range i.1) (fun m ↦ if hm : m < n then
          w ⟨m, hm⟩ else 0) (-(n : ℤ)) fun m _ ↦ by dsimp only [w]; split_ifs <;> omega
        simp only [Finset.card_range, nsmul_eq_mul] at hg
        have := i.isLt; dsimp only [S] at hg ⊢; nlinarith
    have hrk_inj : Function.Injective rk := fun i j hij ↦ Fin.ext <| by
      have hEq := (hcoe i).symm.trans ((congrArg Nat.cast hij).trans (hcoe j))
      rcases lt_trichotomy (S i.1) (S j.1) with _ | hseq | _ <;>
        [nlinarith [i.isLt, j.isLt]; (rw [hseq] at hEq; omega); nlinarith [i.isLt, j.isLt]]
    refine ⟨LinearPreference.ofRank rk hrk_inj, Set.mem_iInter.mpr fun m ↦ ?_⟩
    rw [mem_prefCoverSet_cycleEdge_iff hn]; have hs := hS_step m
    have := hcoe m; have := hcoe (cycleStep hn m); have := m.isLt; have := (cycleStep hn m).isLt
    by_cases hm : g m = forwardCycle n m <;> simp only [hm, ↓reduceIte,
      LinearPreference.ofRank_rel_iff] <;>
        exact_mod_cast (by simp only [w, hm, ↓reduceIte] at hs; nlinarith)
/-- Any `n - 1` edges of the `n`-cycle extend to a strict linear preference
(`main.tex:290-291`). -/
theorem exists_linearPreference_cycleEdge_ne {n : ℕ} (hn : 3 ≤ n) (g : CycleOrientation n)
    (j : Fin n) : ∃ P : LinearPreference (Fin n),
      ∀ m : Fin n, m ≠ j → P ∈ prefCoverSet (cycleEdge hn m, g m) := by
  let m₀ := cycleStep hn j
  have hm₀_ne : m₀ ≠ j := fun hEq ↦ by
    have := congrArg Fin.val hEq; have := j.isLt
    by_cases hj : (j : ℕ) + 1 < n <;> simp only [m₀, cycleStep, hj, ↓reduceDIte] at * <;> omega
  let b := if g m₀ = forwardCycle n m₀ then !(forwardCycle n j) else forwardCycle n j
  obtain ⟨P, hP⟩ := (nonempty_iInter_prefCoverSet_cycleEdge_iff hn (Function.update g j b)).mpr
    (isAcyclicOrientation_iff.mpr ⟨fun h ↦ by
      have := congrFun h j; have := congrFun h m₀; simp_all [b],
    fun h ↦ by
      have := congrFun h j; have := congrFun h m₀; simp_all [b, ← forwardCycle_apply]⟩)
  exact ⟨P, fun m hm ↦ by simpa [hm] using Set.mem_iInter.mp hP m⟩

/-! ### 2. Standard Sphere Generator, Kronecker Dual, and Face-Factoring Vanishing -/

private def sphereHomeomorphStdBoundary (d : ℕ) :
    (TopCat.sphere.{0} d : Type) ≃ₜ Realization (stdB d) :=
  (diskBoundaryHomeomorph (d + 1)).trans ((sphereHomeomorphOfFinrankEq (by simp)).trans
    (realizationStandardSuccSimplexBoundaryHomeomorphSphere d).symm)
private def stdBoundaryIso (m : ℕ) :
    homZ (m + 1) (Realization (stdB (m + 1))) ≃ₗ[ℤ] ℤ :=
  (((homF (m + 1)).mapIso (TopCat.isoOfHomeo (X := TopCat.sphere (m + 1))
    (Y := TopCat.of (Realization (stdB (m + 1))))
    (sphereHomeomorphStdBoundary (m + 1)))).symm ≪≫
    ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) m).app
      (TopCat.sphere.{0} (m + 1))).symm ≪≫
    reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) (m + 1)).toLinearEquiv
private def stdBoundarySingularGen : (d : ℕ) → homZ d (Realization (stdB d))
  | 0 => 0
  | m + 1 => (stdBoundaryIso m).symm 1
private lemma free_singularHomology_stdBoundary (d q : ℕ) :
    Module.Free ℤ (homZ q (Realization (stdB d))) :=
  Module.Free.of_equiv ((homF q).mapIso (TopCat.isoOfHomeo (X := TopCat.sphere d)
    (Y := TopCat.of (Realization (stdB d))) (sphereHomeomorphStdBoundary d))).toLinearEquiv
private lemma int_smul_eq_zsmul {A : Type*} [AddCommGroup A] [Module ℤ A] (r : ℤ) (x : A) :
    @HSMul.hSMul ℤ A A (@instHSMul ℤ A DistribMulAction.toDistribSMul.toSMul) r x =
      @HSMul.hSMul ℤ A A (@instHSMul ℤ A ZSMul.toSMul) r x :=
  (Int.cast_smul_eq_zsmul ℤ r x).trans rfl
private lemma bijective_zsmul_stdBoundarySingularGen {d : ℕ} (hd : 1 ≤ d) :
    Function.Bijective (fun r : ℤ ↦ r • stdBoundarySingularGen d) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  exact (show (fun r : ℤ ↦ r • stdBoundarySingularGen (m + 1)) = (stdBoundaryIso m).symm from
    funext fun r ↦ (map_zsmul (stdBoundaryIso m).symm r 1).symm.trans
      (congrArg (stdBoundaryIso m).symm (by simp))).symm ▸ (stdBoundaryIso m).symm.bijective
private def zsmulLinearEquiv {A : Type} [AddCommGroup A] [Module ℤ A] (x₀ : A)
    (hx₀ : Function.Bijective (fun r : ℤ ↦ r • x₀)) : ℤ ≃ₗ[ℤ] A :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ A x₀) (by
    change Function.Bijective (fun r : ℤ ↦ LinearMap.toSpanSingleton ℤ A x₀ r)
    simpa only [LinearMap.toSpanSingleton_apply, int_smul_eq_zsmul] using hx₀)
private lemma singularKronecker_bijective_of_free_lt (X : Type) [TopologicalSpace X] {d : ℕ}
    (hfree : ∀ j < d, Module.Free ℤ (homZ j X)) : Function.Bijective (kronZ d X) := by
  have hbij := (TopCat.of X).singularKronecker_bijective_of_projective_homology_lt
    (R := ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) d fun j hj ↦
      have := hfree j hj; ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)
  have hlin : ∀ L₁ L₂ : Linear ℤ (ModuleCat.{0} ℤ), L₁ = L₂ := fun L₁ L₂ ↦ by
    cases L₁; cases L₂; congr; funext _ _; exact Subsingleton.elim _ _
  convert hbij; all_goals exact hlin _ _
private def dualCohomologyGenOfHomologyGen (X : Type) [TopologicalSpace X] {d : ℕ}
    (x₀ : homZ d X) (hx₀ : Function.Bijective (fun r : ℤ ↦ r • x₀))
    (hfree : ∀ j < d, Module.Free ℤ (homZ j X)) : cohomZ d X :=
  (LinearEquiv.ofBijective (kronZ d X) (singularKronecker_bijective_of_free_lt X hfree)).symm
    ((ModuleCat.homLinearEquiv (S := ℤ)).symm
      ((zsmulLinearEquiv x₀ hx₀).symm.toLinearMap : _ →ₗ[ℤ] (ModuleCat.of ℤ ℤ : Type)))
private lemma dualCohomologyGen_spec (X : Type) [TopologicalSpace X] {d : ℕ}
    (x₀ : homZ d X) (hx₀ : Function.Bijective (fun r : ℤ ↦ r • x₀))
    (hfree : ∀ j < d, Module.Free ℤ (homZ j X)) :
    let α₀ := dualCohomologyGenOfHomologyGen X x₀ hx₀ hfree
    kronZ d X α₀ x₀ = 1 ∧ Function.Bijective (fun r : ℤ ↦ r • α₀) := by
  intro α₀; have hev : kronZ d X α₀ x₀ = 1 := by
    change ((LinearEquiv.ofBijective (kronZ d X)
      (singularKronecker_bijective_of_free_lt X hfree)) α₀) x₀ = 1
    dsimp only [α₀, dualCohomologyGenOfHomologyGen]; rw [LinearEquiv.apply_symm_apply]
    exact (zsmulLinearEquiv x₀ hx₀).symm_apply_eq.mpr
      (by simp [zsmulLinearEquiv, int_smul_eq_zsmul])
  exact ⟨hev, fun _ _ h ↦ by simpa [map_zsmul, hev] using congrArg (kronZ d X · x₀) h,
    fun α ↦ ⟨kronZ d X α x₀, (singularKronecker_bijective_of_free_lt X hfree).1 <|
      by ext y; obtain ⟨s, rfl⟩ := hx₀.2 y; simp [map_zsmul, hev, mul_comm]⟩⟩
private lemma homZMap_stdBoundary_eq_zero_of_mem {ι : Type} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (φ : SMap (stdB d) K)
    (hmem : Finset.univ.image φ ∈ K) :
    homZMap d φ.realizationMap (stdBoundarySingularGen d) = 0 := by
  let T : AbstractSimplicialComplex ↥(Finset.univ.image φ) := ⊤
  have mT : ∀ {s}, s ∈ T.toPreAbstractSimplicialComplex ↔ s.Nonempty :=
    mem_toPreAbstractSimplicialComplex.trans TauCeti.AbstractSimplicialComplex.mem_top_iff
  let α : SMap (stdB d) T := ⟨fun i ↦ ⟨φ i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
    fun _ hJ ↦ mT.mpr ((mem_standardSuccSimplexBoundary_iff.mp
      (mem_toPreAbstractSimplicialComplex.mp hJ)).1.image _)⟩
  let β : SMap T K := ⟨Subtype.val, fun _ hJ ↦ mem_toPreAbstractSimplicialComplex.mpr
    ((K.isRelLowerSet_faces hmem).2 (fun _ hx ↦ let ⟨y, _, hy⟩ := Finset.mem_image.mp hx
      hy ▸ y.2) ((mT.mp hJ).image _))⟩
  have _ : ContractibleSpace (Realization T) := contractibleSpace_realization_of_isCone
    (v := (⟨φ 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩ : _))
    ⟨mT.mpr (Finset.singleton_nonempty _), fun _ _ ↦ mT.mpr (Finset.insert_nonempty _ _)⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  have _ : Subsingleton (homZ (m + 1) (Realization T)) := ModuleCat.isZero_iff_subsingleton.mp
    ((isZero_reducedSingularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ) _
      (m + 1)).of_iso ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) m).app _).symm)
  rw [← show β.comp α = φ from DFunLike.ext _ _ fun _ ↦ by simp [SimplicialMap.comp_apply, α, β],
    homZMap_smap_comp, ConcreteCategory.comp_apply,
    Subsingleton.elim (homZMap (m + 1) α.realizationMap _) 0, map_zero]

/-! ### 3. Single-Voter Classes `h(g)` and Proof of Lemma 5 (`main.tex:282-294`) -/

/-- The `m`-th vertex `(cycleEdge hn m, g m)` of `δ(g)` in `PrefVertex n` (`main.tex:282`). -/
def prefCycleVertex {n : ℕ} (hn : 3 ≤ n) (g : CycleOrientation n) (m : Fin n) : PrefVertex n :=
  (cycleEdge hn m, g m)
theorem prefCycleVertex_def {n : ℕ} (hn : 3 ≤ n) (g : CycleOrientation n) :
    prefCycleVertex hn g = fun m ↦ (cycleEdge hn m, g m) := by rfl
@[simp] theorem prefCycleVertex_apply {n : ℕ} (hn : 3 ≤ n) (g : CycleOrientation n) (m : Fin n) :
    prefCycleVertex hn g m = (cycleEdge hn m, g m) := by rfl
theorem prefCycleVertex_injective {n : ℕ} (hn : 3 ≤ n) (g : CycleOrientation n) :
    Function.Injective (prefCycleVertex hn g) :=
  fun _ _ h ↦ cycleEdge_injective hn (congrArg Prod.fst h)
/-- Single-voter `(n - 1)`-simplex `δ(g) ⊆ PrefVertex n` (`main.tex:282`). -/
def prefCycleSimplex {n : ℕ} (hn : 3 ≤ n) (g : CycleOrientation n) : Finset (PrefVertex n) :=
  Finset.univ.image (prefCycleVertex hn g)
theorem prefCycleSimplex_def {n : ℕ} (hn : 3 ≤ n) (g : CycleOrientation n) :
    prefCycleSimplex hn g = Finset.univ.image (prefCycleVertex hn g) := by rfl
@[simp] theorem mem_prefCycleSimplex_iff {n : ℕ} (hn : 3 ≤ n) (g : CycleOrientation n)
    {v : PrefVertex n} : v ∈ prefCycleSimplex hn g ↔ ∃ m : Fin n, prefCycleVertex hn g m = v := by
  simp [prefCycleSimplex]
theorem prefCycleSimplex_mem_prefNerve_iff {n : ℕ} (hn : 3 ≤ n) (g : CycleOrientation n) :
    prefCycleSimplex hn g ∈ prefNerve n ↔ IsAcyclicOrientation g := by
  rw [mem_prefNerve_iff, ← nonempty_iInter_prefCoverSet_cycleEdge_iff hn g, show
    (⋂ v ∈ prefCycleSimplex hn g, prefCoverSet v) =
      ⋂ m : Fin n, prefCoverSet (cycleEdge hn m, g m) by ext P; simp]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨_, (mem_prefCycleSimplex_iff hn g).mpr ⟨⟨0, by omega⟩, rfl⟩⟩, h⟩⟩
private def prefCycleMap {n : ℕ} (hn : 3 ≤ n) (g : CycleOrientation n) :
    SMap (stdB (n - 2)) (prefNerve n) where
  toFun := prefCycleVertex hn g ∘ cycleEquiv hn
  map_face' J hJ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_standardSuccSimplexBoundary_iff] at hJ
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_of_ssubset hJ.2
    obtain ⟨P, hP⟩ := exists_linearPreference_cycleEdge_ne hn g (cycleEquiv hn j₀)
    exact mem_toPreAbstractSimplicialComplex.mpr (mem_prefNerve_iff.mpr ⟨hJ.1.image _, P,
      mem_iInter₂_image.mpr fun i hiJ ↦ hP _ fun hEq ↦ hj₀ ((cycleEquiv hn).injective hEq ▸ hiJ)⟩)
/-- Boundary homology class `h(g) = [∂ δ(g)] ∈ H_{n-2}(|N_P|; ℤ)` (`main.tex:282, 285`). -/
def prefCycleClass {n : ℕ} (hn : 3 ≤ n) (g : CycleOrientation n) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (prefNerve n))) :=
  homZMap (n - 2) (prefCycleMap hn g).realizationMap (stdBoundarySingularGen (n - 2))
/-- **Lemma 5 (acyclic branch)** (`main.tex:285-293`): If `g` is acyclic, `h(g) = 0`. -/
theorem prefCycleClass_eq_zero_of_isAcyclicOrientation {n : ℕ} (hn : 3 ≤ n)
    {g : CycleOrientation n} (hg : IsAcyclicOrientation g) : prefCycleClass hn g = 0 :=
  homZMap_stdBoundary_eq_zero_of_mem (by omega) (prefCycleMap hn g) <| by
    rw [show Finset.univ.image (prefCycleMap hn g) = prefCycleSimplex hn g from by
      ext v; simp [prefCycleMap, (cycleEquiv hn).surjective.exists]]
    exact (prefCycleSimplex_mem_prefNerve_iff hn g).mpr hg
private lemma nonempty_iInter_singleVoterCone_iff {n : ℕ} {s : Finset (PrefVertex n)}
    (hs : s.Nonempty) :
    (⋂ v ∈ s, singleVoterCone v).Nonempty ↔ (⋂ v ∈ s, prefCoverSet v).Nonempty := by
  let f : PrefVertex n → ProfileVertex n 1 := fun v ↦ (v.1, fun _ ↦ v.2)
  have hmem : s.image f ∈ manifoldNerve n 1 ↔ s.image f ∈ profileNerve n 1 := by
    rw [manifoldNerve_eq_profileNerve]
  rw [mem_manifoldNerve_iff, mem_profileNerve_iff, and_iff_right (hs.image _),
    and_iff_right (hs.image _)] at hmem
  exact ⟨fun ⟨x, hx⟩ ↦ let ⟨P, hP⟩ := hmem.mp ⟨fun _ ↦ x, mem_iInter₂_image.mpr fun v hv ↦
      mem_profileCone_iff.mpr fun _ ↦ Set.mem_iInter₂.mp hx v hv⟩; ⟨P 0, Set.mem_iInter₂.mpr
      fun v hv ↦ (mem_profileCoverSet_iff.mp (mem_iInter₂_image.mp hP v hv)) 0⟩,
    fun ⟨P, hP⟩ ↦ let ⟨x, hx⟩ := hmem.mpr ⟨fun _ ↦ P, mem_iInter₂_image.mpr fun v hv ↦
      mem_profileCoverSet_iff.mpr fun _ ↦ Set.mem_iInter₂.mp hP v hv⟩; ⟨x 0, Set.mem_iInter₂.mpr
      fun v hv ↦ (mem_profileCone_iff.mp (mem_iInter₂_image.mp hx v hv)) 0⟩⟩
private lemma iUnion_singleVoterCone_forwardCycle {n : ℕ} (hn : 3 ≤ n) :
    (⋃ v ∈ prefCycleSimplex hn (forwardCycle n), singleVoterCone v) =
      { x : zeroSumSubspace n | x ≠ 0 } := by
  ext x; simp only [Set.mem_iUnion, mem_prefCycleSimplex_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨v, _, hxv⟩ hx0 ↦ by
    subst hx0; rw [mem_singleVoterCone_iff] at hxv; cases v.2 <;> simp at hxv, fun hx_ne ↦ by
    by_contra hnone; push Not at hnone
    let xv : Fin n → ℝ := fun i ↦ (x : EuclideanSpace ℝ (Fin n)) i
    have hstep (m : Fin n) : xv m ≤ xv (cycleStep hn m) := not_lt.mp <| by
      have hnm := hnone _ ⟨m, rfl⟩; rw [prefCycleVertex_apply, mem_singleVoterCone_iff] at hnm
      by_cases hm : (m : ℕ) + 1 < n; · simpa [xv, hm] using hnm
      · rw [show m = ⟨n - 1, by omega⟩ from Fin.ext (by have := m.isLt; dsimp; omega)] at hnm ⊢
        simpa [xv, cycleStep, cycleEdge, forwardCycle, show ¬ (n - 1 + 1 < n) by omega] using hnm
    have hle {a b : ℕ} (hab : a ≤ b) (hb : b < n) : xv ⟨a, by omega⟩ ≤ xv ⟨b, hb⟩ := by
      induction b, hab using Nat.le_induction with
      | base => rfl
      | succ s _ ih => simpa [cycleStep, hb] using (ih (by omega)).trans (hstep ⟨s, by omega⟩)
    have hconst (k : Fin n) : xv k = xv ⟨0, by omega⟩ := le_antisymm
      ((hle (Nat.le_sub_one_of_lt k.isLt) (by omega)).trans (by
        simpa [cycleStep, show ¬ (n - 1 + 1 < n) by omega] using hstep ⟨n - 1, by omega⟩))
      (hle k.1.zero_le k.isLt)
    have h : ∑ k : Fin n, xv k = 0 := mem_zeroSumSubspace_iff.mp x.2
    exact hx_ne (Subtype.ext (by ext k; exact (hconst k).trans ((mul_eq_zero.mp <| by
      simpa [hconst] using h).resolve_left (Nat.cast_ne_zero.mpr (by omega)))))⟩
/-- Open halfspaces of `δ(g)` cover `W \ {0}` for oriented `g` (`main.tex:293`). -/
theorem iUnion_singleVoterCone_prefCycleSimplex_eq {n : ℕ} (hn : 3 ≤ n) {g : CycleOrientation n}
    (hg : IsOrientedCycle g) :
    (⋃ v ∈ prefCycleSimplex hn g, singleVoterCone v) = { x : zeroSumSubspace n | x ≠ 0 } := by
  rcases hg with rfl | rfl; · exact iUnion_singleVoterCone_forwardCycle hn
  ext x; have hneg : (-x : zeroSumSubspace n) ∈
      (⋃ v ∈ prefCycleSimplex hn (forwardCycle n), singleVoterCone v) ↔
      x ∈ ⋃ v ∈ prefCycleSimplex hn (reverseCycle n), singleVoterCone v := by
    simp only [Set.mem_iUnion, mem_prefCycleSimplex_iff, exists_prop]
    refine ⟨fun ⟨_, ⟨m, rfl⟩, hm⟩ ↦ ⟨_, ⟨m, rfl⟩, ?_⟩,
      fun ⟨_, ⟨m, rfl⟩, hm⟩ ↦ ⟨_, ⟨m, rfl⟩, ?_⟩⟩ <;>
    · rw [prefCycleVertex_apply, mem_singleVoterCone_iff] at hm ⊢
      by_cases hlt : (m : ℕ) + 1 < n <;>
        simpa [hlt, NegMemClass.coe_neg, PiLp.neg_apply, neg_lt_neg_iff] using hm
  rw [← hneg, iUnion_singleVoterCone_forwardCycle hn]; simp
private def smapOfEquiv {ι κ : Type} [DecidableEq κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (e : ι ≃ κ) (he : ∀ J : Finset ι, J ∈ K ↔ J.image e ∈ L) : SMap K L where
  toFun := e
  map_face' _ hJ := mem_toPreAbstractSimplicialComplex.mpr
    ((he _).mp (mem_toPreAbstractSimplicialComplex.mp hJ))
private lemma isIso_homZMap_smapOfEquiv {ι κ : Type} [DecidableEq κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (e : ι ≃ κ) (he : ∀ J : Finset ι, J ∈ K ↔ J.image e ∈ L) (q : ℕ) :
    IsIso (homZMap q (smapOfEquiv e he).realizationMap) := by
  classical
  let g : SMap L K := ⟨e.symm, fun _ hJ ↦ mem_toPreAbstractSimplicialComplex.mpr
    ((he _).mpr (by simpa [Finset.image_image] using mem_toPreAbstractSimplicialComplex.mp hJ))⟩
  let i := TopCat.isoOfHomeo (X := TopCat.of (Realization K)) (Y := TopCat.of (Realization L))
    (SimplicialMap.realizationHomeomorph (smapOfEquiv e he) g
      (DFunLike.ext _ _ fun _ ↦ by simp [SimplicialMap.comp_apply, smapOfEquiv, g])
      (DFunLike.ext _ _ fun _ ↦ by simp [SimplicialMap.comp_apply, smapOfEquiv, g]))
  rw [show homZMap q (smapOfEquiv e he).realizationMap = (homF q).map i.hom from
    congrArg (homF q).map (TopCat.ext fun _ ↦
      (SimplicialMap.realizationHomeomorph_apply ..).symm)]; infer_instance
private lemma isIso_homZMap_prefCycleMap {n : ℕ} (hn : 3 ≤ n)
    {g : CycleOrientation n} (hg : IsOrientedCycle g) (q : ℕ) :
    IsIso (homZMap q (prefCycleMap hn g).realizationMap) := by
  let I := prefCycleSimplex hn g; let J : Finset (PrefVertex n) := Finset.univ
  let U := singleVoterCone (n := n)
  let hUo {s : Finset (PrefVertex n)} (v) (_ : v ∈ s) := singleVoterCone_isOpen v
  let hUc {s : Finset (PrefVertex n)} (v) (_ : v ∈ s) := singleVoterCone_convex v
  have hIU : (⋃ i ∈ I, U i) = ⋃ j ∈ J, U j :=
    (iUnion_singleVoterCone_prefCycleSimplex_eq hn hg).trans <| Set.Subset.antisymm
      ((iUnion_singleVoterCone_prefCycleSimplex_eq hn (isOrientedCycle_forwardCycle n)).symm ▸
        Set.biUnion_subset_biUnion_left (Finset.subset_univ _))
      fun x hx h0 ↦ let ⟨v, _, h⟩ := Set.mem_iUnion₂.mp hx; by
        subst h0; rw [mem_singleVoterCone_iff] at h; cases v.2 <;> simp at h
  have hiso_lhs : IsIso ((homF q).map (TopCat.ofHom (ContinuousMap.inclusion hIU.subset)) ≫
      (openConvexNerveHomologyIso J U hUo hUc (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) q).hom) := by
    rw [show TopCat.ofHom (ContinuousMap.inclusion hIU.subset) =
      (TopCat.isoOfHomeo (Homeomorph.setCongr hIU)).hom by ext _; rfl]; infer_instance
  rw [openConvexNerveHomologyIso_hom_naturality (I := I) (J := J) (U := U) (W := U)
    hUo hUc hUo hUc (Finset.subset_univ I) (fun _ _ ↦ Set.Subset.rfl)] at hiso_lhs
  let mid := finsetNerveComplexInclusion (I := I) (J := J) (U := U) (W := U)
    (Finset.subset_univ I) (fun _ _ ↦ Set.Subset.rfl)
  have _ : IsIso (homZMap q mid.realizationMap) := IsIso.of_isIso_comp_left
    (openConvexNerveHomologyIso I U hUo hUc (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) q).hom _
  let vMap (i : Fin (n - 2 + 2)) : (PreAbstractSimplicialComplex.finsetNerve I U).vertices :=
    ⟨prefCycleVertex hn g (cycleEquiv hn i), mem_vertices_finsetNerve_iff.mpr
      ⟨(mem_prefCycleSimplex_iff hn g).mpr ⟨_, rfl⟩, singleVoterCone_nonempty _⟩⟩
  let e := Equiv.ofBijective vMap ⟨fun _ _ h ↦ (cycleEquiv hn).injective
    (prefCycleVertex_injective hn g (congrArg Subtype.val h)), fun w ↦
    let ⟨m, hm⟩ := (mem_prefCycleSimplex_iff hn g).mp (mem_vertices_finsetNerve_iff.mp w.2).1
    ⟨(cycleEquiv hn).symm m, Subtype.ext (by dsimp only [vMap]; rw [Equiv.apply_symm_apply, hm])⟩⟩
  have hψ : ∀ σ, σ ∈ stdB (n - 2) ↔ σ.image e ∈ finsetNerveComplex I U := fun σ ↦
    ⟨fun hσ ↦ let hp := mem_prefNerve_iff.mp (mem_toPreAbstractSimplicialComplex.mp
        ((prefCycleMap hn g).map_face' (mem_toPreAbstractSimplicialComplex.mpr hσ)))
      let ⟨x, hx⟩ := (nonempty_iInter_singleVoterCone_iff hp.1).mpr hp.2
      mem_finsetNerveComplex_iff.mpr ⟨(mem_standardSuccSimplexBoundary_iff.mp hσ).1.image _, x,
        mem_iInter₂_image.mpr fun i hi ↦ (show prefCycleMap hn g i = (e i).1 from rfl) ▸
          Set.mem_iInter₂.mp hx _ (Finset.mem_image_of_mem _ hi)⟩,
    fun hσ ↦ let ⟨hne, x, hx⟩ := mem_finsetNerveComplex_iff.mp hσ
      let hIne : I.Nonempty := ⟨_, (mem_prefCycleSimplex_iff hn g).mpr ⟨⟨0, by omega⟩, rfl⟩⟩
      mem_standardSuccSimplexBoundary_iff.mpr ⟨hne.of_image, Finset.ssubset_univ_iff.mpr
        fun hEq ↦ (prefCycleSimplex_mem_prefNerve_iff hn g).mp (mem_prefNerve_iff.mpr ⟨hIne,
          (nonempty_iInter_singleVoterCone_iff hIne).mp ⟨x, Set.mem_iInter₂.mpr fun v hv ↦ by
            obtain ⟨m, rfl⟩ := (mem_prefCycleSimplex_iff hn g).mp hv
            simpa [U, vMap, e] using Set.mem_iInter₂.mp hx (e ((cycleEquiv hn).symm m))
              (Finset.mem_image_of_mem _ (hEq ▸ Finset.mem_univ _))⟩⟩) hg⟩⟩
  let eP : (PreAbstractSimplicialComplex.finsetNerve J U).vertices ≃ PrefVertex n :=
    ⟨Subtype.val, fun v ↦ ⟨v, mem_vertices_finsetNerve_iff.mpr
      ⟨Finset.mem_univ v, singleVoterCone_nonempty v⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have htoPref : ∀ σ, σ ∈ finsetNerveComplex J U ↔ σ.image eP ∈ prefNerve n := fun σ ↦ by
    rw [mem_finsetNerveComplex_iff, mem_prefNerve_iff, Finset.image_nonempty]
    refine and_congr_right fun hne ↦
      Iff.trans ?_ (nonempty_iInter_singleVoterCone_iff (hne.image _))
    simp only [Set.Nonempty, Set.mem_iInter, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]; rfl
  have _ := isIso_homZMap_smapOfEquiv e hψ q; have _ := isIso_homZMap_smapOfEquiv eP htoPref q
  change IsIso (homZMap q (prefCycleMap hn g).realizationMap)
  rw [← show (smapOfEquiv eP htoPref).comp (mid.comp (smapOfEquiv e hψ)) = prefCycleMap hn g from
    DFunLike.ext _ _ fun _ ↦ by simp [SimplicialMap.comp_apply, smapOfEquiv, mid, e, eP, vMap,
      prefCycleMap, finsetNerveComplexInclusion_apply_val], homZMap_smap_comp, homZMap_smap_comp]
  infer_instance
/-- **Lemma 5 (oriented-cycle branch)** (`main.tex:285-294`): If `g` is an oriented cycle, then
`r ↦ r • h(g)` is bijective (`ℤ ≃ₗ[ℤ] H_{n-2}(|N_P|; ℤ)`). -/
theorem bijective_zsmul_prefCycleClass_of_isOrientedCycle {n : ℕ} (hn : 3 ≤ n)
    {g : CycleOrientation n} (hg : IsOrientedCycle g) :
    Function.Bijective (fun r : ℤ ↦ r • prefCycleClass hn g) :=
  have _ := isIso_homZMap_prefCycleMap hn hg (n - 2)
  bijective_zsmul_map_of_isIso (prefCycleMap hn g).realizationMap
    (bijective_zsmul_stdBoundarySingularGen (by omega))
/-- `ℤ`-linear equivalence `ℤ ≃ₗ[ℤ] H_{n-2}(|N_P|; ℤ)` sending `1 ↦ prefCycleClass hn g`. -/
def prefHomologyEquivOfIsOrientedCycle {n : ℕ} (hn : 3 ≤ n) {g : CycleOrientation n}
    (hg : IsOrientedCycle g) :
    ℤ ≃ₗ[ℤ] ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (prefNerve n))) :=
  zsmulLinearEquiv (prefCycleClass hn g) (bijective_zsmul_prefCycleClass_of_isOrientedCycle hn hg)
/-- `h(g)` spans `H_{n-2}(|N_P|; ℤ)` over `ℤ` for oriented `g` (`main.tex:286`). -/
theorem zspan_prefCycleClass_eq_top_of_isOrientedCycle {n : ℕ} (hn : 3 ≤ n)
    {g : CycleOrientation n} (hg : IsOrientedCycle g) :
    Submodule.span ℤ {prefCycleClass hn g} = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ let ⟨r, hr⟩ :=
    (bijective_zsmul_prefCycleClass_of_isOrientedCycle hn hg).2 x
    Submodule.mem_span_singleton.mpr ⟨r, by simpa only [int_smul_eq_zsmul] using hr⟩

/-! ### 4. Canonical `c`, `c^*`, Multi-Voter `h(G)`, and Biorthogonality (`main.tex:296-310`) -/

/-- Fixed canonical oriented cycle `ĝ = forwardCycle n` (`main.tex:296`). -/
abbrev canonicalCycle (n : ℕ) : CycleOrientation n := forwardCycle n
theorem isOrientedCycle_canonicalCycle (n : ℕ) :
    IsOrientedCycle (canonicalCycle n) := isOrientedCycle_forwardCycle n
/-- Canonical generator `c = h(ĝ) ∈ H_{n-2}(|N_P|; ℤ)` (`main.tex:296`). -/
def prefHomologyGen {n : ℕ} (hn : 3 ≤ n) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (prefNerve n))) :=
  prefCycleClass hn (canonicalCycle n)
theorem prefHomologyGen_def {n : ℕ} (hn : 3 ≤ n) :
    prefHomologyGen hn = prefCycleClass hn (canonicalCycle n) := by rfl
theorem bijective_zsmul_prefHomologyGen {n : ℕ} (hn : 3 ≤ n) :
    Function.Bijective (fun r : ℤ ↦ r • prefHomologyGen hn) :=
  bijective_zsmul_prefCycleClass_of_isOrientedCycle hn (isOrientedCycle_canonicalCycle n)
private lemma free_singularHomology_prefNerve {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    Module.Free ℤ (homZ j (Realization (prefNerve n))) :=
  have _ := isIso_homZMap_prefCycleMap hn (isOrientedCycle_canonicalCycle n) j
  have _ := free_singularHomology_stdBoundary (n - 2) j
  Module.Free.of_equiv
    (asIso (homZMap j (prefCycleMap hn (canonicalCycle n)).realizationMap)).toLinearEquiv
/-- Dual cohomology generator `c^* ∈ H^{n-2}(|N_P|; ℤ)` with `(c, c^*) = 1` (`main.tex:296`). -/
def prefCohomologyGen {n : ℕ} (hn : 3 ≤ n) :
    (TopCat.of (Realization (prefNerve n))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n - 2) :=
  dualCohomologyGenOfHomologyGen (Realization (prefNerve n)) (prefHomologyGen hn)
    (bijective_zsmul_prefHomologyGen hn) (fun j _ ↦ free_singularHomology_prefNerve hn j)
@[simp] theorem kronecker_prefCohomologyGen_prefHomologyGen {n : ℕ} (hn : 3 ≤ n) :
    ((TopCat.of (Realization (prefNerve n))).singularKronecker ℤ (n - 2) (prefCohomologyGen hn))
      (prefHomologyGen hn) = 1 := (dualCohomologyGen_spec _ _ _ _).1
theorem kronecker_prefCohomologyGen_prefCycleClass_of_isAcyclicOrientation {n : ℕ} (hn : 3 ≤ n)
    {g : CycleOrientation n} (hg : IsAcyclicOrientation g) :
    ((TopCat.of (Realization (prefNerve n))).singularKronecker ℤ (n - 2) (prefCohomologyGen hn))
      (prefCycleClass hn g) = 0 := by
  rw [prefCycleClass_eq_zero_of_isAcyclicOrientation hn hg, map_zero]
/-- `c^* = prefCohomologyGen hn` generates `H^{n-2}(|N_P|; ℤ)` over `ℤ` (`main.tex:296`). -/
theorem bijective_zsmul_prefCohomologyGen {n : ℕ} (hn : 3 ≤ n) :
    Function.Bijective (fun r : ℤ ↦ r • prefCohomologyGen hn) :=
  (dualCohomologyGen_spec _ _ _ _).2
/-- The `m`-th vertex `(cycleEdge hn m, fun l ↦ G l m)` of `δ(g_1, ..., g_N)` (`main.tex:298`). -/
def profileCycleVertex {n N : ℕ} (hn : 3 ≤ n) (G : Fin N → CycleOrientation n) (m : Fin n) :
    ProfileVertex n N := (cycleEdge hn m, fun l ↦ G l m)
theorem profileCycleVertex_def {n N : ℕ} (hn : 3 ≤ n) (G : Fin N → CycleOrientation n) :
    profileCycleVertex hn G = fun m ↦ (cycleEdge hn m, fun l ↦ G l m) := by rfl
@[simp] theorem profileCycleVertex_apply {n N : ℕ} (hn : 3 ≤ n) (G : Fin N → CycleOrientation n)
    (m : Fin n) : profileCycleVertex hn G m = (cycleEdge hn m, fun l ↦ G l m) := by rfl
theorem profileCycleVertex_injective {n N : ℕ} (hn : 3 ≤ n) (G : Fin N → CycleOrientation n) :
    Function.Injective (profileCycleVertex hn G) :=
  fun _ _ h ↦ cycleEdge_injective hn (congrArg Prod.fst h)
/-- Multi-voter `(n - 1)`-simplex `δ(g_1, ..., g_N) ⊆ ProfileVertex n N` (`main.tex:298`). -/
def profileCycleSimplex {n N : ℕ} (hn : 3 ≤ n) (G : Fin N → CycleOrientation n) :
    Finset (ProfileVertex n N) := Finset.univ.image (profileCycleVertex hn G)
theorem profileCycleSimplex_def {n N : ℕ} (hn : 3 ≤ n) (G : Fin N → CycleOrientation n) :
    profileCycleSimplex hn G = Finset.univ.image (profileCycleVertex hn G) := by rfl
private def profileCycleMap {n N : ℕ} (hn : 3 ≤ n) (G : Fin N → CycleOrientation n) :
    SMap (stdB (n - 2)) (profileNerve n N) where
  toFun := profileCycleVertex hn G ∘ cycleEquiv hn
  map_face' J hJ := by
    rw [mem_toPreAbstractSimplicialComplex, mem_standardSuccSimplexBoundary_iff] at hJ
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_of_ssubset hJ.2
    choose P hP using fun l ↦ exists_linearPreference_cycleEdge_ne hn (G l) (cycleEquiv hn j₀)
    exact mem_toPreAbstractSimplicialComplex.mpr (mem_profileNerve_iff.mpr ⟨hJ.1.image _, P,
      mem_iInter₂_image.mpr fun i hiJ ↦ mem_profileCoverSet_iff.mpr fun l ↦
        hP l _ fun hEq ↦ hj₀ ((cycleEquiv hn).injective hEq ▸ hiJ)⟩)
/-- Multi-voter boundary class `h(g_1, ..., g_N) ∈ H_{n-2}(|N_𝒫|; ℤ)` (`main.tex:298`). -/
def profileCycleClass {n N : ℕ} (hn : 3 ≤ n) (G : Fin N → CycleOrientation n) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (profileNerve n N))) :=
  homZMap (n - 2) (profileCycleMap hn G).realizationMap (stdBoundarySingularGen (n - 2))
theorem profileCycleClass_eq_zero_of_forall_isAcyclicOrientation {n N : ℕ} (hn : 3 ≤ n)
    {G : Fin N → CycleOrientation n} (hG : ∀ l : Fin N, IsAcyclicOrientation (G l)) :
    profileCycleClass hn G = 0 :=
  homZMap_stdBoundary_eq_zero_of_mem (by omega) (profileCycleMap hn G) <| by
    choose P hP using fun l ↦ (nonempty_iInter_prefCoverSet_cycleEdge_iff hn (G l)).mpr (hG l)
    exact mem_profileNerve_iff.mpr ⟨Finset.univ_nonempty.image _, P,
      mem_iInter₂_image.mpr fun i _ ↦ mem_profileCoverSet_iff.mpr fun l ↦
        Set.mem_iInter.mp (hP l) (cycleEquiv hn i)⟩
/-- Coordinate projection naturality `(p_l)_*(h(g_1, ..., g_N)) = h(g_l)` (`main.tex:300`). -/
theorem map_profileProj_profileCycleClass {n N : ℕ} (hn : 3 ≤ n) (G : Fin N → CycleOrientation n)
    (l : Fin N) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (profileProjSimplicialMap l).realizationMap))
        (profileCycleClass hn G) = prefCycleClass hn (G l) := by
  change (homZMap (n - 2) (profileCycleMap hn G).realizationMap ≫
    homZMap (n - 2) (profileProjSimplicialMap l).realizationMap) _ = _
  rw [← homZMap_smap_comp, show (profileProjSimplicialMap l).comp (profileCycleMap hn G) =
    prefCycleMap hn (G l) from DFunLike.ext _ _ fun _ ↦ by
      simp [SimplicialMap.comp_apply, profileCycleMap, prefCycleMap]]; rfl
/-- Canonical acyclic orientation `0 ≻ 1 ≻ ⋯ ≻ n - 1` (`+` on all edges). -/
def canonicalAcyclic (n : ℕ) : CycleOrientation n := fun _ ↦ true
theorem canonicalAcyclic_def (n : ℕ) : canonicalAcyclic n = fun _ ↦ true := by rfl
@[simp] theorem canonicalAcyclic_apply (n : ℕ) (m : Fin n) : canonicalAcyclic n m = true := by rfl
theorem isAcyclicOrientation_canonicalAcyclic {n : ℕ} (hn : 3 ≤ n) :
    IsAcyclicOrientation (canonicalAcyclic n) :=
  (nonempty_iInter_prefCoverSet_cycleEdge_iff hn _).mp ⟨stdLinearPreference n,
    Set.mem_iInter.mpr fun m ↦ by simpa [canonicalAcyclic] using (cycleEdge hn m).2⟩
/-- Candidate basis tuple `(g^l_1, ..., g^l_N)` (`main.tex:302`). -/
def basisOrientationTuple (n : ℕ) {N : ℕ} (l : Fin N) : Fin N → CycleOrientation n :=
  fun k ↦ if k = l then canonicalCycle n else canonicalAcyclic n
theorem basisOrientationTuple_def (n : ℕ) {N : ℕ} (l : Fin N) : basisOrientationTuple n l =
    fun k ↦ if k = l then canonicalCycle n else canonicalAcyclic n := by rfl
@[simp] theorem basisOrientationTuple_apply (n : ℕ) {N : ℕ} (l k : Fin N) :
    basisOrientationTuple n l k = if k = l then canonicalCycle n else canonicalAcyclic n := by rfl
/-- Candidate homology basis element `h_l ∈ H_{n-2}(|N_𝒫|; ℤ)` (`main.tex:302`). -/
def profileBasisClass {n N : ℕ} (hn : 3 ≤ n) (l : Fin N) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (profileNerve n N))) :=
  profileCycleClass hn (basisOrientationTuple n l)
theorem profileBasisClass_def {n N : ℕ} (hn : 3 ≤ n) (l : Fin N) :
    profileBasisClass hn l = profileCycleClass hn (basisOrientationTuple n l) := by rfl
/-- Candidate dual basis element `p_l^*(c^*) ∈ H^{n-2}(|N_𝒫|; ℤ)` (`main.tex:300, 305`). -/
def profileDualBasisClass {n N : ℕ} (hn : 3 ≤ n) (l : Fin N) :
    (TopCat.of (Realization (profileNerve n N))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n - 2) :=
  TopCat.singularCohomologyMap (TopCat.ofHom (profileProjSimplicialMap l).realizationMap)
    (n - 2) (prefCohomologyGen hn)
theorem profileDualBasisClass_def {n N : ℕ} (hn : 3 ≤ n) (l : Fin N) :
    profileDualBasisClass hn l = TopCat.singularCohomologyMap
      (TopCat.ofHom (profileProjSimplicialMap l).realizationMap)
      (n - 2) (prefCohomologyGen hn) := by rfl
/-- Naturality of Kronecker pairing: `(h(G), p_l^*(c^*)) = (h(G_l), c^*)` (`main.tex:309`). -/
theorem kronecker_profileDualBasisClass_profileCycleClass {n N : ℕ} (hn : 3 ≤ n)
    (G : Fin N → CycleOrientation n) (l : Fin N) :
    ((TopCat.of (Realization (profileNerve n N))).singularKronecker ℤ (n - 2)
      (profileDualBasisClass hn l)) (profileCycleClass hn G) =
    ((TopCat.of (Realization (prefNerve n))).singularKronecker ℤ (n - 2)
      (prefCohomologyGen hn)) (prefCycleClass hn (G l)) := by
  rw [profileDualBasisClass_def, TopCat.singularKronecker_naturality, ConcreteCategory.comp_apply,
    map_profileProj_profileCycleClass]
/-- General Kronecker biorthogonality for any tuple `G` with `G k = ĝ` and acyclic `G j` for
`j ≠ k` (`main.tex:302, 309`). -/
theorem kronecker_profileDualBasisClass_of_isAcyclicOrientation {n N : ℕ} (hn : 3 ≤ n)
    {G : Fin N → CycleOrientation n} {k : Fin N} (hGk : G k = canonicalCycle n)
    (hG_acyc : ∀ j : Fin N, j ≠ k → IsAcyclicOrientation (G j)) (l : Fin N) :
    ((TopCat.of (Realization (profileNerve n N))).singularKronecker ℤ (n - 2)
      (profileDualBasisClass hn l)) (profileCycleClass hn G) = if k = l then 1 else 0 := by
  rw [kronecker_profileDualBasisClass_profileCycleClass]; split_ifs with hkl
  · subst hkl; rw [hGk, ← prefHomologyGen_def]
    exact kronecker_prefCohomologyGen_prefHomologyGen hn
  · exact kronecker_prefCohomologyGen_prefCycleClass_of_isAcyclicOrientation hn
      (hG_acyc l (Ne.symm hkl))
/-- Kronecker biorthogonality `(h_k, p_l^*(c^*)) = δ_{kl}` (`main.tex:309`). -/
@[simp] theorem kronecker_profileDualBasisClass_profileBasisClass {n N : ℕ} (hn : 3 ≤ n)
    (k l : Fin N) :
    ((TopCat.of (Realization (profileNerve n N))).singularKronecker ℤ (n - 2)
      (profileDualBasisClass hn l)) (profileBasisClass hn k) = if k = l then 1 else 0 :=
  kronecker_profileDualBasisClass_of_isAcyclicOrientation hn (by simp) (fun j hj ↦ by
    rw [basisOrientationTuple_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    exact isAcyclicOrientation_canonicalAcyclic hn) l

/-! ### 5. Outcome Nerve Generators `d`, `d^*` and Action of `f_*` (`main.tex:319-331`) -/

private lemma outcomeBoundary_iff {n : ℕ} (hn : 3 ≤ n) (e : Fin (n - 2 + 2) ≃ Fin n)
    (J : Finset (Fin (n - 2 + 2))) :
    J ∈ stdB (n - 2) ↔ J.image e ∈ outcomeNerve n (by omega) := by
  rw [mem_standardSuccSimplexBoundary_iff, mem_outcomeNerve_iff, Finset.image_nonempty,
    Finset.ssubset_univ_iff, Finset.ssubset_univ_iff]
  exact and_congr_right fun _ ↦ not_congr ⟨fun h ↦ Finset.eq_univ_iff_forall.mpr fun y ↦
    Finset.mem_image.mpr ⟨e.symm y, h ▸ Finset.mem_univ _, e.apply_symm_apply y⟩,
    fun h ↦ Finset.eq_univ_iff_forall.mpr fun x ↦ by
      simpa [e.injective.eq_iff] using Finset.ext_iff.mp h (e x)⟩
private abbrev outcomeBoundaryMapOfBijective {n : ℕ} (hn : 3 ≤ n) (ψ : Fin (n - 2 + 2) → Fin n)
    (hbij : Function.Bijective ψ) : SMap (stdB (n - 2)) (outcomeNerve n (by omega)) :=
  smapOfEquiv (Equiv.ofBijective ψ hbij) (outcomeBoundary_iff hn _)
private abbrev outcomeStep {n : ℕ} (hn : 3 ≤ n) := cycleStep hn ∘ cycleEquiv hn
private lemma outcomeStep_bij {n : ℕ} (hn : 3 ≤ n) : Function.Bijective (outcomeStep hn) :=
  (cycleStep_bijective hn).comp (cycleEquiv hn).bijective
/-- Oriented generator of `H_{n-2}(|N_A|; ℤ)` calibrated to `cycleStep hn` (`main.tex:319`). -/
def outcomeHomologyGen {n : ℕ} (hn : 3 ≤ n) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (outcomeNerve n (by omega)))) :=
  homZMap (n - 2) (outcomeBoundaryMapOfBijective hn (outcomeStep hn)
    (outcomeStep_bij hn)).realizationMap (stdBoundarySingularGen (n - 2))
theorem bijective_zsmul_outcomeHomologyGen {n : ℕ} (hn : 3 ≤ n) :
    Function.Bijective (fun r : ℤ ↦ r • outcomeHomologyGen hn) :=
  have _ := isIso_homZMap_smapOfEquiv (Equiv.ofBijective (outcomeStep hn) (outcomeStep_bij hn))
    (outcomeBoundary_iff hn _) (n - 2)
  bijective_zsmul_map_of_isIso _ (bijective_zsmul_stdBoundarySingularGen (by omega))
private lemma free_singularHomology_outcomeNerve {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    Module.Free ℤ (homZ j (Realization (outcomeNerve n (by omega)))) :=
  have _ := free_singularHomology_stdBoundary (n - 2) j
  Module.Free.of_equiv ((homF j).mapIso (TopCat.isoOfHomeo (X := TopCat.of (Realization (stdB
    (n - 2)))) (Y := TopCat.of (Realization (outcomeNerve n (by omega))))
    (outcomeNerveRealizationHomeomorphStandardBoundary (n := n) (by omega)).symm)).toLinearEquiv
/-- Dual cohomology generator `d^* ∈ H^{n-2}(|N_A|; ℤ)` (`main.tex:319`). -/
def outcomeCohomologyGen {n : ℕ} (hn : 3 ≤ n) :
    (TopCat.of (Realization (outcomeNerve n (by omega)))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n - 2) :=
  dualCohomologyGenOfHomologyGen (Realization (outcomeNerve n (by omega))) (outcomeHomologyGen hn)
    (bijective_zsmul_outcomeHomologyGen hn) (fun j _ ↦ free_singularHomology_outcomeNerve hn j)
@[simp] theorem kronecker_outcomeCohomologyGen_outcomeHomologyGen {n : ℕ} (hn : 3 ≤ n) :
    ((TopCat.of (Realization (outcomeNerve n (by omega)))).singularKronecker ℤ (n - 2)
      (outcomeCohomologyGen hn)) (outcomeHomologyGen hn) = 1 :=
  (dualCohomologyGen_spec _ _ _ _).1
/-- `d^* = outcomeCohomologyGen hn` generates `H^{n-2}(|N_A|; ℤ)` freely (`main.tex:319`). -/
theorem bijective_zsmul_outcomeCohomologyGen {n : ℕ} (hn : 3 ≤ n) :
    Function.Bijective (fun r : ℤ ↦ r • outcomeCohomologyGen hn) :=
  (dualCohomologyGen_spec _ _ _ _).2
/-- Non-injective vertex action on `δ(G)` collapses `f_*(h(G))` to `0` (`main.tex:326`). -/
theorem inducedHomology_profileCycleClass_eq_zero_of_not_injective {n N : ℕ} [NeZero n]
    (hn : 3 ≤ n) {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f)
    (hf_unan : IsUnanimous f) {G : Fin N → CycleOrientation n} (hnot :
      ¬ Function.Injective (fun m : Fin n ↦ inducedVertexMap f (profileCycleVertex hn G m))) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj
      (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom (inducedSimplicialMap (by omega) f hf_mono hf_unan).realizationMap))
        (profileCycleClass hn G) = 0 := by
  let φ := (inducedSimplicialMap (by omega) f hf_mono hf_unan).comp (profileCycleMap hn G)
  change (homZMap (n - 2) (profileCycleMap hn G).realizationMap ≫
    homZMap (n - 2) (inducedSimplicialMap (by omega) f hf_mono hf_unan).realizationMap) _ = 0
  rw [← homZMap_smap_comp]
  exact homZMap_stdBoundary_eq_zero_of_mem (by omega) φ (mem_outcomeNerve_iff.mpr
    ⟨Finset.univ_nonempty.image _, Finset.ssubset_univ_iff.mpr fun hEq ↦ hnot fun a b h ↦
      (cycleEquiv hn).symm.injective <| ((Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨fun y ↦ let ⟨x, _, hx⟩ := Finset.mem_image.mp (hEq ▸ Finset.mem_univ y); ⟨x, hx⟩,
          by simp; omega⟩).1 (by simpa [φ, SimplicialMap.comp_apply, profileCycleMap])⟩)
/-- Injective vertex action on `δ(G)` sends `(f_*(h(G)), d^*)` to `±1`, and to `1` when the
vertex action equals `cycleStep hn` (`main.tex:328-331`). -/
theorem kronecker_inducedHomology_profileCycleClass_of_injective {n N : ℕ} [NeZero n]
    (hn : 3 ≤ n) {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f)
    (hf_unan : IsUnanimous f) {G : Fin N → CycleOrientation n} (hinj : Function.Injective
      (fun m : Fin n ↦ inducedVertexMap f (profileCycleVertex hn G m))) : (((TopCat.of
      (Realization (outcomeNerve n (by omega)))).singularKronecker ℤ (n - 2)
      (outcomeCohomologyGen hn)) ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
      (n - 2)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (inducedSimplicialMap (by omega) f
      hf_mono hf_unan).realizationMap)) (profileCycleClass hn G)) = 1 ∨ ((TopCat.of (Realization
      (outcomeNerve n (by omega)))).singularKronecker ℤ (n - 2) (outcomeCohomologyGen hn))
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj (ModuleCat.of ℤ
      ℤ)).map (TopCat.ofHom (inducedSimplicialMap (by omega) f hf_mono hf_unan).realizationMap))
      (profileCycleClass hn G)) = -1) ∧ ((∀ m : Fin n, inducedVertexMap f (profileCycleVertex hn G
      m) = cycleStep hn m) →
      ((TopCat.of (Realization (outcomeNerve n (by omega)))).singularKronecker ℤ (n - 2)
      (outcomeCohomologyGen hn)) ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
      (n - 2)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (inducedSimplicialMap (by omega) f
      hf_mono hf_unan).realizationMap)) (profileCycleClass hn G)) = 1) := by
  let ψ := fun i ↦ inducedVertexMap f (profileCycleVertex hn G (cycleEquiv hn i))
  have hψ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩).comp
    (cycleEquiv hn).bijective
  let θ := outcomeBoundaryMapOfBijective hn ψ hψ
  have hf_img : ((homF (n - 2)).map (TopCat.ofHom (inducedSimplicialMap (by omega) f hf_mono
      hf_unan).realizationMap)) (profileCycleClass hn G) =
      homZMap (n - 2) θ.realizationMap (stdBoundarySingularGen (n - 2)) := by
    change (homZMap (n - 2) (profileCycleMap hn G).realizationMap ≫
      homZMap (n - 2) (inducedSimplicialMap (by omega) f hf_mono hf_unan).realizationMap) _ = _
    rw [← homZMap_smap_comp, show (inducedSimplicialMap (by omega) f hf_mono hf_unan).comp
      (profileCycleMap hn G) = θ from DFunLike.ext _ _ fun _ ↦ by
        simp [SimplicialMap.comp_apply, profileCycleMap, θ, smapOfEquiv, ψ]]
  refine ⟨?_, fun hstep ↦ ?_⟩
  · have _ := isIso_homZMap_smapOfEquiv (Equiv.ofBijective ψ hψ)
      (outcomeBoundary_iff hn _) (n - 2)
    let eθ := (asIso (homZMap (n - 2) θ.realizationMap)).toLinearEquiv
    obtain ⟨s, hs⟩ := (bijective_zsmul_stdBoundarySingularGen (by omega)).2
      (eθ.symm (outcomeHomologyGen hn))
    have h := congrArg (fun z ↦ kronZ (n - 2) _ (outcomeCohomologyGen hn) (eθ z)) hs
    rw [map_zsmul, eθ.apply_symm_apply, map_zsmul,
      kronecker_outcomeCohomologyGen_outcomeHomologyGen, smul_eq_mul] at h
    rw [hf_img]; exact (Int.eq_one_or_neg_one_of_mul_eq_one' h).imp (·.2) (·.2)
  · rw [hf_img, show θ = outcomeBoundaryMapOfBijective hn (outcomeStep hn) (outcomeStep_bij hn)
      from DFunLike.ext _ _ fun i ↦ hstep (cycleEquiv hn i)]
    exact kronecker_outcomeCohomologyGen_outcomeHomologyGen hn

end Papers.arxiv_2309_03123
