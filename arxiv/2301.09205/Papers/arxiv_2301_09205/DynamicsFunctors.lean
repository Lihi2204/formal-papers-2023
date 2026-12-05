module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suddhasattwa Das, "The categorical basis of
   dynamical entropy", arXiv:2301.09205, https://arxiv.org/abs/2301.09205, DOI:
   https://doi.org/10.1007/s10485-024-09763-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09205.ScaleAndCovers
public import PaperLib.CategoryTheory.Monad.Endofunctor.Iterate
public import PaperLib.Dynamics.TopologicalEntropy.Metric
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise

/-!
# Categorical Dynamics Functors, Covering and Metric Complexity, and Kan Extensions

This module formalizes Section 5 (*Functors induced by the dynamics*) and the metric
spanning-versus-separation natural transformations $\eta_{2, 3}$ and $\eta_{3, 2}$ of Section 6 of
`arXiv:2301.09205` (*The categorical basis of dynamical entropy* by Suddhasattwa Das).

For any category $\mathcal{C}$ with finite coproducts and endofunctor $F : \mathcal{C} \to
\mathcal{C}$, we construct `dynFunctor` sending $(n, c)$ to $\coprod_{t < n} F^t(c)$. For a
continuous self-map $T : \Omega \to \Omega$, we define `pullbackOpenCover`, `dynOpenCover`, the
natural isomorphism `dynOpenCoverIsoDynFunctor`, the covering-number functors `covNumFunctor` and
`covNumNatFunctor`, and the open-cover complexity functor `coverEntropyFunctor` into `RatesCat`.

On pseudometric spaces, we construct `pressureTwoFunctor`, `pressureThreeFunctor`, and the
completed-scale strict separation functor `strictPressureThreeUnitFunctor` (sandwiched on `EpsCat`
with `pressureThreeFunctor` via $1/2$-rescaling), formalize `orbitSepVal` and `orbitSpanVal`, prove
`orbitSepKanFunctor_eps_eq_pressureThree` for $n \ge 1$ and the $1/2$-rescaling sandwich for
`closedSpanKanFunctor`, record tent-map witnesses on $[0, 1]$, and establish `etaTwoThree` and
`etaThreeTwo`.

## Main declarations

- `dynFunctor`, `dynFunctor_obj`, `iota_dynFunctor_map`: categorical dynamics functor
  $(n, c) \mapsto \coprod_{t < n} F^t(c)$ on any category with finite coproducts.
- `pullbackOpenCover`, `dynOpenCover`, `dynOpenCoverIsoDynFunctor`, `covNumFunctor`,
  `covNumNatFunctor`, `coverEntropyFunctor`: open-cover pullback, dynamical refinement, covering
  numbers, and complexity functor into `ℕ ⥤ ℝ≥0∞`.
- `pressureTwoFunctor`, `pressureThreeFunctor`, `IsStrictBowenSeparated`,
  `isStrictBowenSeparated_iff_bowenDist`, `strictPressureThreeUnitFunctor`,
  `strictPressureThreeUnitFunctor_eps_le_pressureThree`,
  `pressureThree_le_strictPressureThreeUnitFunctor_half`: metric spanning/separation rate functors
  $\mathcal{P}_2, \mathcal{P}_3$ and strict separation on `UnitScaleCat`.
- `finsetCardFunctor`, `orbitSepVal`, `orbitSepAtFunctor`, `orbitSepKanFunctor`,
  `isPointwiseLeftKanExtensionOrbitSep`, `orbitSepKanFunctor_eps_eq_pressureThree`: left Kan
  extension for $\mathcal{P}_3$.
- `nonemptyFinsetCardFunctor`, `orbitSpanVal`, `orbitSpanAtFunctor`, `closedSpanKanFunctor`,
  `isPointwiseRightKanExtensionClosedSpan`, `closedSpanKanFunctor_le_pressureTwo`,
  `pressureTwo_le_closedSpanKanFunctor_half`: right Kan extension for $\mathcal{P}_2$.
- `tentUnitInterval`, `continuous_tentUnitInterval`, `literalSpanInf_tentUnitInterval_eq_one`,
  `literalSepSup_tentUnitInterval_eq_top`, `not_monotone_orbitSpanAtFunctor_time`,
  `zeroHalfFinset`, `not_monotone_orbitSepAtFunctor_time`: continuum tent-map witnesses on
  $[0, 1]$.
- `etaTwoThree`, `etaThreeTwo`: structural natural transformations between $\mathcal{P}_2$ and
  $\mathcal{P}_3$.

## Source correspondence

Corresponds to `2023_09_24_ec.tex`:

- Section 5: `dynFunctor`, `dynFunctor_obj`, `iota_dynFunctor_map`.
- Section 5, Equations `(10)`–`(13)`: `pullbackOpenCover`, `dynOpenCover`,
  `dynOpenCoverIsoDynFunctor`, `covNumFunctor`, `covNumNatFunctor`, `coverEntropyFunctor`.
- Section 1, Equations `(1)`–`(4)` and Section 5, Equations `(15)`–`(16)`: `pressureTwoFunctor`,
  `pressureThreeFunctor`,
  `IsStrictBowenSeparated`, `strictPressureThreeUnitFunctor`,
  `strictPressureThreeUnitFunctor_eps_le_pressureThree`,
  `pressureThree_le_strictPressureThreeUnitFunctor_half`, `finsetCardFunctor`, `orbitSepVal`,
  `orbitSepAtFunctor`, `orbitSepKanFunctor`, `isPointwiseLeftKanExtensionOrbitSep`,
  `orbitSepKanFunctor_eps_eq_pressureThree`, `orbitSpanVal`, `orbitSpanAtFunctor`,
  `closedSpanKanFunctor`, `isPointwiseRightKanExtensionClosedSpan`,
  `closedSpanKanFunctor_le_pressureTwo`, `pressureTwo_le_closedSpanKanFunctor_half`.
- Section 6, Equation `(19)`: `etaTwoThree`, `etaThreeTwo`.

## Formalization notes

Statement discrepancies in `arXiv:2301.09205` resolved with explicit witnesses on $[0, 1]$:

1. **Inequality direction and boundary degenerate subsets in metric spanning and separation**
   (Equation `(4)` `\label{eqn:def:P2_P3}`, Equation `(15)` `\label{eqn:def:OrbCovSep}`,
   Equation `(16)` `\label{eqn:def:_P2_P3_fnctr}`): Equations `(4)` and `(16)` write
   $\mathrm{metric\text{-}span}(A, d_n) > \varepsilon$ for $H_2$ / $\mathcal{P}_2$ and
   $\mathrm{metric\text{-}sep}(A, d_n) < \varepsilon$ for $H_3$ / $\mathcal{P}_3$. On $[0, 1]$ with
   `tentUnitInterval`, the literal formulas evaluate to $1$
   (`literalSpanInf_tentUnitInterval_eq_one`) and $\top$ (`literalSepSup_tentUnitInterval_eq_top`),
   while both `orbitSpanVal` and `orbitSepVal` fail covariance in $n$ into $[0, 1]^{\mathrm{op}}$
   (Equation `(15)`, `not_monotone_orbitSpanAtFunctor_time`,
   `not_monotone_orbitSepAtFunctor_time`). Fixing $n$ fibrewise, setting $\mathrm{sep}(A, d_n) = 1$
   for $|A| \le 1$, and restricting `orbitSpanVal` to nonempty subsets yields pointwise Kan
   extensions (`orbitSepKanFunctor_eps_eq_pressureThree`, `closedSpanKanFunctor_le_pressureTwo`,
   `pressureTwo_le_closedSpanKanFunctor_half`).
-/

@[expose] public section

namespace CategoryTheory.Functor
export PaperLib.CategoryTheory.Functor (iter)
end CategoryTheory.Functor

namespace Papers.arxiv_2301_09205

open CategoryTheory Set Dynamics ENNReal
open scoped NNReal ENNReal Papers.arxiv_2301_09205

section CategoricalDynamicsFunctor

variable {C : Type*} [Category* C] [Limits.HasFiniteCoproducts C]

/-- Categorical dynamics functor `ℕ × C ⥤ C` sending `(n, c)` to `∐_{t : Fin n} F^t(c)`. -/
noncomputable def dynFunctor (F : C ⥤ C) : ℕ × C ⥤ C where
  obj p := ∐ fun t : Fin p.1 ↦ (F.iter (t : ℕ)).obj p.2
  map {p q} u := Limits.Sigma.desc fun t : Fin p.1 ↦
    (F.iter (t : ℕ)).map u.2 ≫
      Limits.Sigma.ι (fun s : Fin q.1 ↦ (F.iter (s : ℕ)).obj q.2) (Fin.castLE (leOfHom u.1) t)
  map_id _ := by
    ext t
    simp only [Limits.Sigma.ι_comp_desc, prod_id_snd, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
    rfl
  map_comp _ _ := by
    ext t
    simp only [Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_comp_desc_assoc, prod_comp_snd,
      CategoryTheory.Functor.map_comp, Category.assoc]
    rfl

/-- Definitional evaluation of `dynFunctor` on pair objects. -/
theorem dynFunctor_obj_def (F : C ⥤ C) (p : ℕ × C) :
    (dynFunctor F).obj p = ∐ fun t : Fin p.1 ↦ (F.iter (t : ℕ)).obj p.2 := rfl

/-- Evaluation of `dynFunctor` at `(n, c)`. -/
theorem dynFunctor_obj (F : C ⥤ C) (n : ℕ) (c : C) :
    (dynFunctor F).obj (n, c) = ∐ fun t : Fin n ↦ (F.iter (t : ℕ)).obj c := rfl

/-- Coproduct injection naturality for morphisms under `dynFunctor`. -/
@[reassoc, simp]
theorem iota_dynFunctor_map (F : C ⥤ C) {p q : ℕ × C} (u : p ⟶ q) (t : Fin p.1) :
    Limits.Sigma.ι (fun s : Fin p.1 ↦ (F.iter (s : ℕ)).obj p.2) t ≫ (dynFunctor F).map u =
      (F.iter (t : ℕ)).map u.2 ≫
        Limits.Sigma.ι (fun s : Fin q.1 ↦ (F.iter (s : ℕ)).obj q.2)
          (Fin.castLE (leOfHom u.1) t) := by simp [dynFunctor]

end CategoricalDynamicsFunctor

section OpenCoverDynamics

section TopologicalCovers

variable {Ω : Type*} [TopologicalSpace Ω] {T : Ω → Ω}

/-- Open-cover pullback endofunctor $T^* : \mathrm{OpenCover}\,\Omega \to
\mathrm{OpenCover}\,\Omega$ induced by continuous $T : \Omega \to \Omega$. -/
def pullbackOpenCover (hT : Continuous T) : OpenCover Ω ⥤ OpenCover Ω :=
  Monotone.functor (f := fun a ↦
    { sets := coverPreimage T a.sets
      isOpenCover_univ := (a.isOpenCover_univ.mono_left (Set.subset_univ _)).coverPreimage hT })
    fun _ _ hab ↦ isCoverRefinement_iff.mpr fun _ hS ↦ by
      obtain ⟨B, hB, rfl⟩ := mem_coverPreimage_iff.mp hS
      obtain ⟨A, hA, hBA⟩ := isCoverRefinement_iff.mp hab B hB
      exact ⟨T ⁻¹' A, mem_coverPreimage_iff.mpr ⟨A, hA, rfl⟩, Set.preimage_mono hBA⟩

/-- Definitional unfolding of `pullbackOpenCover` on underlying set families. -/
theorem pullbackOpenCover_obj_def (hT : Continuous T) (a : OpenCover Ω) :
    ((pullbackOpenCover hT).obj a).sets = coverPreimage T a.sets := rfl

@[simp, grind =] theorem sets_pullbackOpenCover_obj (hT : Continuous T) (a : OpenCover Ω) :
    ((pullbackOpenCover hT).obj a).sets = coverPreimage T a.sets := rfl

/-- Iterating `pullbackOpenCover hT` $k$ times pulls back open covers along $T^{[k]}$. -/
@[simp] theorem sets_pullbackOpenCover_iter_obj (hT : Continuous T) (k : ℕ) (a : OpenCover Ω) :
    (((pullbackOpenCover hT).iter k).obj a).sets = coverPreimage (T^[k]) a.sets := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [PaperLib.CategoryTheory.Functor.iter_succ_obj, sets_pullbackOpenCover_obj, ih,
      ← coverPreimage_comp, Function.iterate_succ]

/-- Open-cover dynamics functor $\mathrm{Dyn}_T : \mathbb{N} \times \mathrm{OpenCover}\,\Omega \to
\mathrm{OpenCover}\,\Omega$ sending $(n, \alpha)$ to `dynSetCover T α.sets n`. -/
def dynOpenCover (hT : Continuous T) : ℕ × OpenCover Ω ⥤ OpenCover Ω where
  obj p := ⟨dynSetCover T p.2.sets p.1, p.2.isOpenCover_univ.dynSetCover_univ hT Set.univ p.1⟩
  map {p q} u := homOfLE <| isCoverRefinement_iff.mpr fun E hE ↦ by
    have hn : p.1 ≤ q.1 := leOfHom u.1
    have ha : p.2 ≤ q.2 := leOfHom u.2
    rcases p with ⟨n₁, a₁⟩; rcases q with ⟨n₂, a₂⟩
    cases n₁ with
    | zero => exact ⟨Set.univ, by simp, Set.subset_univ E⟩
    | succ m₁ =>
      obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₂ ≠ 0)
      obtain ⟨B, hB, rfl⟩ := mem_dynSetCover_succ_iff.mp hE
      have hm : m₁ + 1 ≤ m₂ + 1 := hn
      choose A hAa₁ hBA using fun k : Fin (m₁ + 1) ↦
        isCoverRefinement_iff.mp ha (B (Fin.castLE hm k)) (hB (Fin.castLE hm k))
      refine ⟨⋂ k : Fin (m₁ + 1), T^[(k : ℕ)] ⁻¹' A k,
        mem_dynSetCover_succ_iff.mpr ⟨A, hAa₁, rfl⟩, fun x hx ↦ ?_⟩
      simp only [Set.mem_iInter, Set.mem_preimage] at hx ⊢
      exact fun k ↦ hBA k (hx (Fin.castLE hm k))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Definitional unfolding of `dynOpenCover` on underlying set families. -/
theorem dynOpenCover_obj_def (hT : Continuous T) (p : ℕ × OpenCover Ω) :
    ((dynOpenCover hT).obj p).sets = dynSetCover T p.2.sets p.1 := rfl

@[simp, grind =] theorem sets_dynOpenCover_obj (hT : Continuous T) (p : ℕ × OpenCover Ω) :
    ((dynOpenCover hT).obj p).sets = dynSetCover T p.2.sets p.1 := rfl

/-- Natural isomorphism `dynOpenCover hT ≅ dynFunctor (pullbackOpenCover hT)`. -/
noncomputable def dynOpenCoverIsoDynFunctor (hT : Continuous T) :
    dynOpenCover hT ≅ dynFunctor (pullbackOpenCover hT) :=
  NatIso.ofComponents
    (fun p ↦
      { hom := homOfLE <| by
          rcases p with ⟨n, a⟩
          cases n with
          | zero => exact isCoverRefinement_iff.mpr fun S _ ↦ ⟨Set.univ, by simp, Set.subset_univ S⟩
          | succ m =>
            refine isCoverRefinement_iff.mpr fun S hS ↦ ?_
            have hle : ∀ t : Fin (m + 1),
                ((pullbackOpenCover hT).iter (t : ℕ)).obj a ≤
                  (dynFunctor (pullbackOpenCover hT)).obj (m + 1, a) := fun t ↦
              leOfHom (Limits.Sigma.ι
                (fun s : Fin (m + 1) ↦ ((pullbackOpenCover hT).iter (s : ℕ)).obj a) t)
            have hex : ∀ t : Fin (m + 1), ∃ A ∈ a.sets, S ⊆ T^[(t : ℕ)] ⁻¹' A := fun t ↦ by
              obtain ⟨B, hB, hSB⟩ := isCoverRefinement_iff.mp (hle t) S hS
              rw [sets_pullbackOpenCover_iter_obj, mem_coverPreimage_iff] at hB
              obtain ⟨A, hAa, rfl⟩ := hB; exact ⟨A, hAa, hSB⟩
            choose A hAa hSA using hex
            refine ⟨⋂ t : Fin (m + 1), T^[(t : ℕ)] ⁻¹' A t, ?_, Set.subset_iInter hSA⟩
            simpa only [sets_dynOpenCover_obj, mem_dynSetCover_succ_iff] using ⟨A, hAa, rfl⟩
        inv := Limits.Sigma.desc fun t : Fin p.1 ↦ homOfLE <| by
          rcases p with ⟨n, a⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Fin.pos t))
          refine isCoverRefinement_iff.mpr fun E hE ↦ ?_
          rw [sets_dynOpenCover_obj, mem_dynSetCover_succ_iff] at hE
          obtain ⟨A, hAa, rfl⟩ := hE
          refine ⟨T^[(t : ℕ)] ⁻¹' A t, ?_, Set.iInter_subset _ t⟩
          rw [sets_pullbackOpenCover_iter_obj, mem_coverPreimage_iff]; exact ⟨A t, hAa t, rfl⟩
        hom_inv_id := Subsingleton.elim _ _
        inv_hom_id := Subsingleton.elim _ _ })
    fun _ ↦ Subsingleton.elim _ _

end TopologicalCovers

/-- Subcover cardinality functor $\mathrm{cov} : \mathrm{OpenCover}\,\Omega \to
\mathbb{R}_{\ge 0\infty}$. -/
noncomputable def covNumFunctor (Ω : Type*) [TopologicalSpace Ω] : OpenCover Ω ⥤ ℝ≥0∞ :=
  Monotone.functor (f := fun a ↦ (subcoverMincard Set.univ a.sets : ℝ≥0∞)) fun _ _ hab ↦
    ENat.toENNReal_mono (hab.subcoverMincard_le Set.univ)

/-- Definitional evaluation of `covNumFunctor` on objects. -/
theorem covNumFunctor_obj_def (Ω : Type*) [TopologicalSpace Ω] (a : OpenCover Ω) :
    (covNumFunctor Ω).obj a = (subcoverMincard Set.univ a.sets : ℝ≥0∞) := rfl

@[simp, grind =] theorem covNumFunctor_obj (Ω : Type*) [TopologicalSpace Ω] (a : OpenCover Ω) :
    (covNumFunctor Ω).obj a = (subcoverMincard Set.univ a.sets : ℝ≥0∞) := rfl

/-- Finite natural-number covering number functor `OpenCover Ω ⥤ ℕ` on a compact space $\Omega$. -/
noncomputable def covNumNatFunctor (Ω : Type*) [TopologicalSpace Ω] [CompactSpace Ω] :
    OpenCover Ω ⥤ ℕ :=
  Monotone.functor (f := fun a ↦ (subcoverMincard Set.univ a.sets).toNat) fun _ b hab ↦
    ENat.toNat_le_toNat (hab.subcoverMincard_le Set.univ)
      (subcoverMincard_lt_top_of_isCompact isCompact_univ b.isOpenCover_univ).ne

/-- Definitional evaluation of `covNumNatFunctor` on objects. -/
theorem covNumNatFunctor_obj_def (Ω : Type*) [TopologicalSpace Ω] [CompactSpace Ω]
    (a : OpenCover Ω) : (covNumNatFunctor Ω).obj a = (subcoverMincard Set.univ a.sets).toNat := rfl

@[simp, grind =] theorem covNumNatFunctor_obj (Ω : Type*) [TopologicalSpace Ω] [CompactSpace Ω]
    (a : OpenCover Ω) : (covNumNatFunctor Ω).obj a = (subcoverMincard Set.univ a.sets).toNat := rfl

/-- On a compact space, `covNumFunctor` agrees with `covNumNatFunctor` cast into `ℝ≥0∞`. -/
theorem covNumFunctor_obj_eq_natCast {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    (a : OpenCover Ω) : (covNumFunctor Ω).obj a = ((covNumNatFunctor Ω).obj a : ℝ≥0∞) := by
  have hfin := (subcoverMincard_lt_top_of_isCompact isCompact_univ a.isOpenCover_univ).ne
  rw [covNumFunctor_obj, covNumNatFunctor_obj, ← ENat.toENNReal_coe, ENat.natCast_toNat hfin]

/-- Construct a natural transformation into `RatesCat` from pointwise inequalities. -/
def ratesNatTransOfPointwiseLE {C : Type*} [Category* C] {F G : C ⥤ RatesCat}
    (h : ∀ (c : C) (n : ℕ), (F.obj c).obj n ≤ (G.obj c).obj n) : F ⟶ G where
  app c := { app := fun n ↦ homOfLE (h c n), naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  naturality _ _ _ := by ext n; exact Subsingleton.elim _ _

/-- Extract the pointwise inequality at `(c, n)` from a natural transformation into `RatesCat`. -/
theorem le_of_ratesNatTrans {C : Type*} [Category* C] {F G : C ⥤ RatesCat} (η : F ⟶ G) (c : C)
    (n : ℕ) : (F.obj c).obj n ≤ (G.obj c).obj n := leOfHom ((η.app c).app n)

/-- Open-cover complexity functor $h : \mathrm{OpenCover}\,\Omega \to \mathrm{RatesCat}$, currying
and flipping `dynOpenCover hT ⋙ covNumFunctor Ω`. -/
noncomputable def coverEntropyFunctor {Ω : Type*} [TopologicalSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) : OpenCover Ω ⥤ RatesCat :=
  (CategoryTheory.Functor.curry.obj (dynOpenCover hT ⋙ covNumFunctor Ω)).flip

/-- Definitional unfolding of `coverEntropyFunctor`. -/
theorem coverEntropyFunctor_def {Ω : Type*} [TopologicalSpace Ω] {T : Ω → Ω} (hT : Continuous T) :
    coverEntropyFunctor hT =
      (CategoryTheory.Functor.curry.obj (dynOpenCover hT ⋙ covNumFunctor Ω)).flip := rfl

@[simp, grind =] theorem coverEntropyFunctor_obj_obj {Ω : Type*} [TopologicalSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) (α : OpenCover Ω) (n : ℕ) :
    ((coverEntropyFunctor hT).obj α).obj n =
      (subcoverMincard Set.univ (dynSetCover T α.sets n) : ℝ≥0∞) := rfl

end OpenCoverDynamics

section MetricSpanAndSeparationFunctors

/-- Coercion from `ℕ∞` to `ℝ≥0∞` commutes with arbitrary suprema. -/
theorem enat_toENNReal_iSup {ι : Sort*} (f : ι → ℕ∞) :
    ((⨆ i, f i : ℕ∞) : ℝ≥0∞) = ⨆ i, (f i : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ENat.toENNReal_mono (le_iSup f i))
  rcases eq_top_or_lt_top (⨆ i, f i) with htop | hfin
  · rw [htop, ENat.toENNReal_top, ← ENNReal.iSup_natCast]
    refine iSup_le fun m ↦ ?_
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp (htop ▸ WithTop.coe_lt_top m)
    exact le_iSup_of_le i (by exact_mod_cast hi.le)
  · rcases isEmpty_or_nonempty ι with _ | _
    · simp
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.ne
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [← hk]; simp
    · obtain ⟨i, hi⟩ := lt_iSup_iff.mp (show ((k - 1 : ℕ) : ℕ∞) < ⨆ i, f i by
        rw [← hk]; exact_mod_cast Nat.sub_one_lt hk0)
      have hki : (k : ℕ∞) ≤ f i := by
        rcases eq_top_or_lt_top (f i) with hfi | hfi
        · exact hfi ▸ le_top
        · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfi.ne
          rw [← hm] at hi ⊢; have := Nat.cast_lt.mp hi; exact Nat.cast_le.mpr (by omega)
      rw [← hk]; exact le_iSup_of_le i (by exact_mod_cast hki)

/-- Coercion from `ℕ∞` to `ℝ≥0∞` commutes with arbitrary infima. -/
theorem enat_toENNReal_iInf {ι : Sort*} (f : ι → ℕ∞) :
    ((⨅ i, f i : ℕ∞) : ℝ≥0∞) = ⨅ i, (f i : ℝ≥0∞) := by
  refine le_antisymm (le_iInf fun i ↦ ENat.toENNReal_mono (iInf_le f i)) ?_
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · obtain ⟨i, hi⟩ := Set.mem_range.mp (ciInf_mem f)
    rw [← hi]; exact iInf_le (fun j ↦ (f j : ℝ≥0∞)) i

/-- Metric spanning rate functor $\mathcal{P}_2 : \mathrm{EpsCat} \to \mathrm{RatesCat}$. -/
noncomputable def pressureTwoFunctor (Ω : Type*) [PseudoMetricSpace Ω] (T : Ω → Ω) :
    EpsCat ⥤ RatesCat where
  obj e := Monotone.functor (f := fun n ↦ (metricSpanMincard T Set.univ n (epsVal e) : ℝ≥0∞))
    fun _ _ hmn ↦ ENat.toENNReal_mono <| by
      rw [metricSpanMincard_eq_coverMincard, metricSpanMincard_eq_coverMincard]
      exact coverMincard_monotone_time T Set.univ (metricEntourage (epsVal e)) hmn
  map u :=
    { app := fun n ↦ homOfLE <| ENat.toENNReal_mono <| by
        rw [metricSpanMincard_eq_coverMincard, metricSpanMincard_eq_coverMincard]
        exact coverMincard_antitone T Set.univ n fun _ hp ↦
          lt_of_lt_of_le (mem_metricEntourage_iff.mp hp) (eps_le_iff.mp (leOfHom u))
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  map_id _ := by ext n; exact Subsingleton.elim _ _
  map_comp _ _ := by ext n; exact Subsingleton.elim _ _

/-- Definitional evaluation of `pressureTwoFunctor` at `(e, n)`. -/
theorem pressureTwoFunctor_obj_obj_def (Ω : Type*) [PseudoMetricSpace Ω] (T : Ω → Ω) (e : EpsCat)
    (n : ℕ) :
    ((pressureTwoFunctor Ω T).obj e).obj n =
      (metricSpanMincard T Set.univ n (epsVal e) : ℝ≥0∞) := rfl

@[simp, grind =] theorem pressureTwoFunctor_obj_obj (Ω : Type*) [PseudoMetricSpace Ω] (T : Ω → Ω)
    (e : EpsCat) (n : ℕ) :
    ((pressureTwoFunctor Ω T).obj e).obj n =
      (metricSpanMincard T Set.univ n (epsVal e) : ℝ≥0∞) := rfl

/-- Metric separation rate functor $\mathcal{P}_3 : \mathrm{EpsCat} \to \mathrm{RatesCat}$. -/
noncomputable def pressureThreeFunctor (Ω : Type*) [PseudoMetricSpace Ω] (T : Ω → Ω) :
    EpsCat ⥤ RatesCat where
  obj e := Monotone.functor (f := fun n ↦ (metricSepMaxcard T Set.univ n (epsVal e) : ℝ≥0∞))
    fun _ _ hmn ↦ ENat.toENNReal_mono <| by
      rw [metricSepMaxcard_def, metricSepMaxcard_def]
      refine biSup_mono fun s hs ↦ ?_
      rw [isMetricSeparated_iff] at hs ⊢
      exact ⟨hs.1, fun _ hx _ hy hne ↦
        let ⟨k, hk, hdist⟩ := hs.2 hx hy hne; ⟨k, lt_of_lt_of_le hk hmn, hdist⟩⟩
  map u :=
    { app := fun n ↦ homOfLE <| ENat.toENNReal_mono <| by
        rw [metricSepMaxcard_def, metricSepMaxcard_def]
        refine biSup_mono fun s hs ↦ ?_
        rw [isMetricSeparated_iff] at hs ⊢
        exact ⟨hs.1, fun _ hx _ hy hne ↦
          let ⟨k, hk, hdist⟩ := hs.2 hx hy hne
          ⟨k, hk, (eps_le_iff.mp (leOfHom u)).trans hdist⟩⟩
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  map_id _ := by ext n; exact Subsingleton.elim _ _
  map_comp _ _ := by ext n; exact Subsingleton.elim _ _

/-- Definitional evaluation of `pressureThreeFunctor` at `(e, n)`. -/
theorem pressureThreeFunctor_obj_obj_def (Ω : Type*) [PseudoMetricSpace Ω] (T : Ω → Ω) (e : EpsCat)
    (n : ℕ) :
    ((pressureThreeFunctor Ω T).obj e).obj n =
      (metricSepMaxcard T Set.univ n (epsVal e) : ℝ≥0∞) := rfl

@[simp, grind =] theorem pressureThreeFunctor_obj_obj (Ω : Type*) [PseudoMetricSpace Ω] (T : Ω → Ω)
    (e : EpsCat) (n : ℕ) :
    ((pressureThreeFunctor Ω T).obj e).obj n =
      (metricSepMaxcard T Set.univ n (epsVal e) : ℝ≥0∞) := rfl

/-- Strict `(n, r)`-separation predicate: distinct points in `A` separate by `> r` before `n`. -/
def IsStrictBowenSeparated {Ω : Type*} [PseudoMetricSpace Ω] (T : Ω → Ω) (n : ℕ) (r : ℝ)
    (A : Finset Ω) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ k < n, r < dist (T^[k] x) (T^[k] y)

/-- Definitional unfolding of `IsStrictBowenSeparated`. -/
theorem isStrictBowenSeparated_def {Ω : Type*} [PseudoMetricSpace Ω] (T : Ω → Ω) (n : ℕ) (r : ℝ)
    (A : Finset Ω) : IsStrictBowenSeparated T n r A =
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ k < n, r < dist (T^[k] x) (T^[k] y)) := rfl

@[simp, grind =] theorem isStrictBowenSeparated_iff {Ω : Type*} [PseudoMetricSpace Ω] {T : Ω → Ω}
    {n : ℕ} {r : ℝ} {A : Finset Ω} : IsStrictBowenSeparated T n r A ↔
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ k < n, r < dist (T^[k] x) (T^[k] y) := Iff.rfl

/-- For `1 ≤ n`, `IsStrictBowenSeparated T n r A` iff pairwise `r < bowenDist T n x y` on `A`. -/
theorem isStrictBowenSeparated_iff_bowenDist {Ω : Type*} [PseudoMetricSpace Ω] {T : Ω → Ω} {n : ℕ}
    (hn : 1 ≤ n) {r : ℝ} {A : Finset Ω} : IsStrictBowenSeparated T n r A ↔
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → r < bowenDist T n x y := by
  cases n with
  | zero => omega
  | succ m =>
    refine forall₂_congr fun x _ ↦ forall₂_congr fun y _ ↦ imp_congr_right fun _ ↦ ?_
    rw [bowenDist_succ, Finset.lt_sup'_iff]
    exact ⟨fun ⟨k, hk, hgt⟩ ↦ ⟨⟨k, hk⟩, Finset.mem_univ _, hgt⟩,
      fun ⟨j, _, hgt⟩ ↦ ⟨j.1, j.2, hgt⟩⟩

/-- Completed-scale strict separation rate functor `UnitScaleCat ⥤ RatesCat`. -/
noncomputable def strictPressureThreeUnitFunctor (Ω : Type*) [PseudoMetricSpace Ω] (T : Ω → Ω) :
    UnitScaleCat ⥤ RatesCat where
  obj u := Monotone.functor
    (f := fun n ↦ ⨆ (A : Finset Ω) (_ : IsStrictBowenSeparated T n (unitScaleVal u) A),
      (A.card : ℝ≥0∞))
    fun _ _ hmn ↦ iSup₂_mono' fun A hA ↦ ⟨A, fun x hx y hy hne ↦
      let ⟨k, hk, hgt⟩ := hA x hx y hy hne; ⟨k, lt_of_lt_of_le hk hmn, hgt⟩, le_rfl⟩
  map f :=
    { app := fun _ ↦ homOfLE <| iSup₂_mono' fun A hA ↦ ⟨A, fun x hx y hy hne ↦
        let ⟨k, hk, hgt⟩ := hA x hx y hy hne
        ⟨k, hk, (unitScale_le_iff.mp (leOfHom f)).trans_lt hgt⟩, le_rfl⟩
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  map_id _ := by ext n; exact Subsingleton.elim _ _
  map_comp _ _ := by ext n; exact Subsingleton.elim _ _

/-- Definitional evaluation of `strictPressureThreeUnitFunctor` at `(u, n)`. -/
theorem strictPressureThreeUnitFunctor_obj_obj_def (Ω : Type*) [PseudoMetricSpace Ω] (T : Ω → Ω)
    (u : UnitScaleCat) (n : ℕ) : ((strictPressureThreeUnitFunctor Ω T).obj u).obj n =
      ⨆ (A : Finset Ω) (_ : IsStrictBowenSeparated T n (unitScaleVal u) A), (A.card : ℝ≥0∞) := rfl

@[simp, grind =] theorem strictPressureThreeUnitFunctor_obj_obj (Ω : Type*) [PseudoMetricSpace Ω]
    (T : Ω → Ω) (u : UnitScaleCat) (n : ℕ) : ((strictPressureThreeUnitFunctor Ω T).obj u).obj n =
      ⨆ (A : Finset Ω) (_ : IsStrictBowenSeparated T n (unitScaleVal u) A), (A.card : ℝ≥0∞) := rfl

/-- Lower sandwich bound on `EpsCat`: strict separation at `e` is at most `pressureThreeFunctor`. -/
theorem strictPressureThreeUnitFunctor_eps_le_pressureThree (Ω : Type*) [PseudoMetricSpace Ω]
    (T : Ω → Ω) (e : EpsCat) (n : ℕ) :
    ((strictPressureThreeUnitFunctor Ω T).obj
      (mkUnitScale (epsVal e) (epsVal_pos e).le (epsVal_le_one e))).obj n ≤
      ((pressureThreeFunctor Ω T).obj e).obj n := by
  rw [strictPressureThreeUnitFunctor_obj_obj, unitScaleVal_mkUnitScale,
    pressureThreeFunctor_obj_obj, metricSepMaxcard_def, enat_toENNReal_iSup]
  simp_rw [enat_toENNReal_iSup, ENat.toENNReal_coe]
  exact iSup₂_mono' fun A hA ↦ ⟨A, ⟨Set.subset_univ _, fun x hx y hy hne ↦
    let ⟨k, hk, hgt⟩ := hA x hx y hy hne; ⟨k, hk, hgt.le⟩⟩, le_rfl⟩

/-- Upper $1/2$-rescaling sandwich bound on `EpsCat` for `pressureThreeFunctor`. -/
theorem pressureThree_le_strictPressureThreeUnitFunctor_half (Ω : Type*) [PseudoMetricSpace Ω]
    (T : Ω → Ω) (e : EpsCat) (n : ℕ) :
    ((pressureThreeFunctor Ω T).obj e).obj n ≤ ((strictPressureThreeUnitFunctor Ω T).obj
      (mkUnitScale (min (1 / 2 * epsVal e) 1)
        (le_min (by positivity [epsVal_pos e]) zero_le_one) (min_le_right _ _))).obj n := by
  rw [pressureThreeFunctor_obj_obj, strictPressureThreeUnitFunctor_obj_obj,
    unitScaleVal_mkUnitScale, metricSepMaxcard_def, enat_toENNReal_iSup]
  simp_rw [enat_toENNReal_iSup, ENat.toENNReal_coe]
  have hhalf : min (1 / 2 * epsVal e) 1 < epsVal e :=
    (min_le_left _ _).trans_lt (by linarith [epsVal_pos e])
  exact iSup₂_mono' fun A hA ↦ ⟨A, fun x hx y hy hne ↦
    let ⟨k, hk, hge⟩ := hA.2 hx hy hne; ⟨k, hk, hhalf.trans_le hge⟩, le_rfl⟩

/-- Finite-subset cardinality functor $|\cdot| : \mathrm{Finset}\,\Omega \to
\mathbb{R}_{\ge 0\infty}$. -/
def finsetCardFunctor (Ω : Type*) : Finset Ω ⥤ ℝ≥0∞ :=
  Monotone.functor (f := fun A ↦ (A.card : ℝ≥0∞)) fun _ _ hAB ↦
    Nat.cast_le.mpr (Finset.card_le_card hAB)

/-- Definitional evaluation of `finsetCardFunctor` on objects. -/
theorem finsetCardFunctor_obj_def (Ω : Type*) (A : Finset Ω) :
    (finsetCardFunctor Ω).obj A = (A.card : ℝ≥0∞) := rfl

@[simp, grind =] theorem finsetCardFunctor_obj (Ω : Type*) (A : Finset Ω) :
    (finsetCardFunctor Ω).obj A = (A.card : ℝ≥0∞) := rfl

/-- On a bounded pseudometric space, `bowenDist T n x y ≤ Metric.diam Set.univ`. -/
theorem bowenDist_le_diam_univ {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω] (T : Ω → Ω)
    (n : ℕ) (x y : Ω) : bowenDist T n x y ≤ Metric.diam (Set.univ : Set Ω) := by
  cases n with
  | zero => rw [bowenDist_zero]; exact Metric.diam_nonneg
  | succ _ =>
    rw [bowenDist_succ, Finset.sup'_le_iff]
    exact fun _ _ ↦ Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ
      (Set.mem_univ _) (Set.mem_univ _)

/-- On a bounded pseudometric space of diameter at most $1$, `bowenDist T n x y ≤ 1`. -/
theorem bowenDist_le_one {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω]
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω) (n : ℕ) (x y : Ω) :
    bowenDist T n x y ≤ 1 := (bowenDist_le_diam_univ T n x y).trans hdiam

section OrbitSeparation

section PseudoMetric

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- Minimum pairwise Bowen distance $\min_{x \ne y \in A} d_n(x, y)$ of a finite subset
$A \subseteq \Omega$, defaulting to $1$ when $|A| \le 1$. -/
noncomputable def orbitSepVal (T : Ω → Ω) (n : ℕ) (A : Finset Ω) : ℝ :=
  sInf {r : ℝ | ((A : Set Ω).Subsingleton ∧ r = 1) ∨
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ r = bowenDist T n x y}

/-- Definitional unfolding of `orbitSepVal`. -/
theorem orbitSepVal_def (T : Ω → Ω) (n : ℕ) (A : Finset Ω) :
    orbitSepVal T n A = sInf {r : ℝ | ((A : Set Ω).Subsingleton ∧ r = 1) ∨
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ r = bowenDist T n x y} := rfl

private theorem orbitSepSet_nonempty (T : Ω → Ω) (n : ℕ) (A : Finset Ω) :
    {r : ℝ | ((A : Set Ω).Subsingleton ∧ r = 1) ∨
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ r = bowenDist T n x y}.Nonempty := by
  by_cases hsub : (A : Set Ω).Subsingleton
  · exact ⟨1, Or.inl ⟨hsub, rfl⟩⟩
  · obtain ⟨x, hx, y, hy, hne⟩ := Set.not_subsingleton_iff.mp hsub
    exact ⟨bowenDist T n x y, Or.inr ⟨x, hx, y, hy, hne, rfl⟩⟩

private theorem orbitSepSet_bddBelow (T : Ω → Ω) (n : ℕ) (A : Finset Ω) :
    BddBelow {r : ℝ | ((A : Set Ω).Subsingleton ∧ r = 1) ∨
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ r = bowenDist T n x y} :=
  ⟨0, by rintro _ (⟨_, rfl⟩ | ⟨x, _, y, _, _, rfl⟩); exacts [zero_le_one, bowenDist_nonneg T n x y]⟩

/-- When `A.card ≤ 1`, `orbitSepVal T n A = 1`. -/
theorem orbitSepVal_of_card_le_one (T : Ω → Ω) (n : ℕ) {A : Finset Ω} (hA : A.card ≤ 1) :
    orbitSepVal T n A = 1 := by
  have hsub : (A : Set Ω).Subsingleton := fun x hx y hy ↦ Finset.card_le_one.mp hA x hx y hy
  refine le_antisymm (csInf_le (orbitSepSet_bddBelow T n A) (Or.inl ⟨hsub, rfl⟩))
    (le_csInf (orbitSepSet_nonempty T n A) ?_)
  rintro _ (⟨_, rfl⟩ | ⟨x, hx, y, hy, hne, rfl⟩); exacts [le_rfl, absurd (hsub hx hy) hne]

/-- `orbitSepVal T n A` is always nonnegative. -/
theorem orbitSepVal_nonneg (T : Ω → Ω) (n : ℕ) (A : Finset Ω) : 0 ≤ orbitSepVal T n A :=
  le_csInf (orbitSepSet_nonempty T n A) <| by
    rintro _ (⟨_, rfl⟩ | ⟨x, _, y, _, _, rfl⟩); exacts [zero_le_one, bowenDist_nonneg T n x y]

/-- For any distinct elements `x ≠ y` in `A`, `orbitSepVal T n A ≤ bowenDist T n x y`. -/
theorem orbitSepVal_le_bowenDist (T : Ω → Ω) (n : ℕ) {A : Finset Ω} {x y : Ω} (hx : x ∈ A)
    (hy : y ∈ A) (hne : x ≠ y) : orbitSepVal T n A ≤ bowenDist T n x y :=
  csInf_le (orbitSepSet_bddBelow T n A) (Or.inr ⟨x, hx, y, hy, hne, rfl⟩)

/-- For $r \le 1$, `r ≤ orbitSepVal T n A` iff distinct points in `A` separate by $\ge r$. -/
theorem le_orbitSepVal_iff {T : Ω → Ω} {n : ℕ} {A : Finset Ω} {r : ℝ} (hr1 : r ≤ 1) :
    r ≤ orbitSepVal T n A ↔ (A : Set Ω).Pairwise fun x y ↦ r ≤ bowenDist T n x y := by
  rw [orbitSepVal_def, le_csInf_iff (orbitSepSet_bddBelow T n A) (orbitSepSet_nonempty T n A)]
  refine ⟨fun h x hx y hy hne ↦ h _ (Or.inr ⟨x, hx, y, hy, hne, rfl⟩), fun h ↦ ?_⟩
  rintro _ (⟨_, rfl⟩ | ⟨x, hx, y, hy, hne, rfl⟩); exacts [hr1, h hx hy hne]

end PseudoMetric

section BoundedUnit

variable {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω]

/-- On a bounded pseudometric space of diameter at most $1$, `orbitSepVal T n A ≤ 1`. -/
theorem orbitSepVal_le_one (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω) (n : ℕ)
    (A : Finset Ω) : orbitSepVal T n A ≤ 1 := by
  obtain ⟨r, hr⟩ := orbitSepSet_nonempty T n A
  refine (csInf_le (orbitSepSet_bddBelow T n A) hr).trans ?_
  rcases hr with ⟨_, rfl⟩ | ⟨x, _, y, _, _, rfl⟩; exacts [le_rfl, bowenDist_le_one hdiam T n x y]

/-- Larger finite subsets have smaller or equal `orbitSepVal` when `Metric.diam Set.univ ≤ 1`. -/
theorem orbitSepVal_anti (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω) (n : ℕ)
    {A B : Finset Ω} (hAB : A ⊆ B) : orbitSepVal T n B ≤ orbitSepVal T n A :=
  (le_orbitSepVal_iff (orbitSepVal_le_one hdiam T n B)).mpr fun _ hx _ hy hne ↦
    orbitSepVal_le_bowenDist T n (hAB hx) (hAB hy) hne

/-- Fibrewise orbit-separation functor `Finset Ω ⥤ UnitScaleCat` at horizon `n`. -/
noncomputable def orbitSepAtFunctor (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω)
    (n : ℕ) : Finset Ω ⥤ UnitScaleCat :=
  Monotone.functor (f := fun A ↦
    mkUnitScale (orbitSepVal T n A) (orbitSepVal_nonneg T n A) (orbitSepVal_le_one hdiam T n A))
    fun _ _ hAB ↦ orbitSepVal_anti hdiam T n hAB

/-- Definitional evaluation of `orbitSepAtFunctor` on objects. -/
theorem orbitSepAtFunctor_obj_def (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω)
    (n : ℕ) (A : Finset Ω) :
    (orbitSepAtFunctor hdiam T n).obj A =
      mkUnitScale (orbitSepVal T n A) (orbitSepVal_nonneg T n A)
        (orbitSepVal_le_one hdiam T n A) := rfl

@[simp, grind =] theorem unitScaleVal_orbitSepAtFunctor_obj
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω) (n : ℕ) (A : Finset Ω) :
    unitScaleVal ((orbitSepAtFunctor hdiam T n).obj A) = orbitSepVal T n A := rfl

/-- Pointwise left Kan extension functor `UnitScaleCat ⥤ ℝ≥0∞` along `orbitSepAtFunctor`. -/
noncomputable def orbitSepKanFunctor (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω)
    (n : ℕ) : UnitScaleCat ⥤ ℝ≥0∞ :=
  Monotone.functor
    (f := fun u ↦ ⨆ (A : Finset Ω) (_ : (orbitSepAtFunctor hdiam T n).obj A ≤ u),
      (finsetCardFunctor Ω).obj A)
    fun _ _ huv ↦ iSup₂_mono' fun A hA ↦ ⟨A, hA.trans huv, le_rfl⟩

/-- Definitional evaluation of `orbitSepKanFunctor` on objects. -/
theorem orbitSepKanFunctor_obj_def (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω)
    (n : ℕ) (u : UnitScaleCat) :
    (orbitSepKanFunctor hdiam T n).obj u =
      ⨆ (A : Finset Ω) (_ : (orbitSepAtFunctor hdiam T n).obj A ≤ u),
        (finsetCardFunctor Ω).obj A := rfl

@[simp, grind =] theorem orbitSepKanFunctor_obj (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    (T : Ω → Ω) (n : ℕ) (u : UnitScaleCat) :
    (orbitSepKanFunctor hdiam T n).obj u =
      ⨆ (A : Finset Ω) (_ : unitScaleVal u ≤ orbitSepVal T n A), (A.card : ℝ≥0∞) := rfl

/-- Left extension of `finsetCardFunctor Ω` along `orbitSepAtFunctor hdiam T n`. -/
noncomputable def orbitSepLeftExtension (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω)
    (n : ℕ) : Functor.LeftExtension (orbitSepAtFunctor hdiam T n) (finsetCardFunctor Ω) :=
  Functor.LeftExtension.mk (orbitSepKanFunctor hdiam T n)
    { app := fun A ↦ homOfLE (le_iSup₂_of_le A
        (le_rfl : (orbitSepAtFunctor hdiam T n).obj A ≤ (orbitSepAtFunctor hdiam T n).obj A) le_rfl)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- `orbitSepLeftExtension hdiam T n` is a pointwise left Kan extension. -/
noncomputable def isPointwiseLeftKanExtensionOrbitSep
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω) (n : ℕ) :
    (orbitSepLeftExtension hdiam T n).IsPointwiseLeftKanExtension := fun _ ↦
  { desc := fun s ↦ homOfLE <| iSup₂_le fun _ hA ↦
      leOfHom (s.ι.app (CostructuredArrow.mk (homOfLE hA)))
    fac := fun _ _ ↦ Subsingleton.elim _ _
    uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- `orbitSepKanFunctor hdiam T n` is the left Kan extension along `orbitSepAtFunctor hdiam T n`. -/
instance instIsLeftKanExtensionOrbitSepKanFunctor (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    (T : Ω → Ω) (n : ℕ) :
    (orbitSepKanFunctor hdiam T n).IsLeftKanExtension (orbitSepLeftExtension hdiam T n).hom :=
  (isPointwiseLeftKanExtensionOrbitSep hdiam T n).isLeftKanExtension

/-- For every $n \ge 1$ and $e \in \mathrm{EpsCat}$, `orbitSepKanFunctor` agrees identically with
`((pressureThreeFunctor Ω T).obj e).obj n`. -/
theorem orbitSepKanFunctor_eps_eq_pressureThree (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    (T : Ω → Ω) {n : ℕ} (hn : 1 ≤ n) (e : EpsCat) :
    (orbitSepKanFunctor hdiam T n).obj
      (mkUnitScale (epsVal e) (epsVal_pos e).le (epsVal_le_one e)) =
      ((pressureThreeFunctor Ω T).obj e).obj n := by
  rw [orbitSepKanFunctor_obj, unitScaleVal_mkUnitScale, pressureThreeFunctor_obj_obj,
    metricSepMaxcard_def, enat_toENNReal_iSup]
  simp_rw [enat_toENNReal_iSup, ENat.toENNReal_coe]
  refine iSup_congr fun A ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
  rw [le_orbitSepVal_iff (epsVal_le_one e), isMetricSeparated_iff_bowenDist hn]
  exact ⟨fun h ↦ ⟨Set.subset_univ _, h⟩, fun h ↦ h.2⟩

end BoundedUnit

end OrbitSeparation

section OrbitSpanning

/-- Construct a `NonemptyFinset Ω` from a finite subset and a nonemptiness proof. -/
def mkNonemptyFinset {Ω : Type*} (A : Finset Ω) (hA : A.Nonempty) : NonemptyFinset Ω := ⟨A, hA⟩

/-- Cardinality functor `NonemptyFinset Ω ⥤ ℝ≥0∞` sending `A` to `(A.1.card : ℝ≥0∞)`. -/
def nonemptyFinsetCardFunctor (Ω : Type*) : NonemptyFinset Ω ⥤ ℝ≥0∞ :=
  Monotone.functor (f := fun A ↦ (A.1.card : ℝ≥0∞)) fun _ _ hAB ↦
    Nat.cast_le.mpr (Finset.card_le_card hAB)

/-- Definitional evaluation of `nonemptyFinsetCardFunctor` on objects. -/
theorem nonemptyFinsetCardFunctor_obj_def (Ω : Type*) (A : NonemptyFinset Ω) :
    (nonemptyFinsetCardFunctor Ω).obj A = (A.1.card : ℝ≥0∞) := rfl

@[simp, grind =] theorem nonemptyFinsetCardFunctor_obj (Ω : Type*) (A : NonemptyFinset Ω) :
    (nonemptyFinsetCardFunctor Ω).obj A = (A.1.card : ℝ≥0∞) := rfl

/-- Orbit metric span $\sup_{x \in \Omega} \min_{a \in A} d_n(x, a)$ of a nonempty finite subset. -/
noncomputable def orbitSpanVal {Ω : Type*} [PseudoMetricSpace Ω] (T : Ω → Ω) (n : ℕ)
    (A : NonemptyFinset Ω) : ℝ :=
  sSup (Set.range fun x : Ω ↦ A.1.inf' A.2 fun a ↦ bowenDist T n x a)

/-- Definitional unfolding of `orbitSpanVal`. -/
theorem orbitSpanVal_def {Ω : Type*} [PseudoMetricSpace Ω] (T : Ω → Ω) (n : ℕ)
    (A : NonemptyFinset Ω) :
    orbitSpanVal T n A =
      sSup (Set.range fun x : Ω ↦ A.1.inf' A.2 fun a ↦ bowenDist T n x a) := rfl

/-- `orbitSpanVal T n A` is always nonnegative. -/
theorem orbitSpanVal_nonneg {Ω : Type*} [PseudoMetricSpace Ω] (T : Ω → Ω) (n : ℕ)
    (A : NonemptyFinset Ω) : 0 ≤ orbitSpanVal T n A :=
  Real.sSup_nonneg <| by
    rintro _ ⟨x, rfl⟩
    exact Finset.le_inf' A.2 _ fun a _ ↦ bowenDist_nonneg T n x a

private theorem continuous_bowenDist_left {Ω : Type*} [PseudoMetricSpace Ω] {T : Ω → Ω}
    (hT : Continuous T) (n : ℕ) (a : Ω) : Continuous fun x : Ω ↦ bowenDist T n x a := by
  cases n with
  | zero => simpa only [bowenDist_zero] using continuous_const
  | succ m =>
    have hpi : Continuous (Finset.univ.sup' Finset.univ_nonempty
        fun (k : Fin (m + 1)) x ↦ dist (T^[(k : ℕ)] x) (T^[(k : ℕ)] a)) :=
      Continuous.finset_sup' Finset.univ_nonempty fun (k : Fin (m + 1)) _ ↦
        (hT.iterate k.1).dist continuous_const
    have heq : (fun x : Ω ↦ bowenDist T (m + 1) x a) = Finset.univ.sup' Finset.univ_nonempty
        fun (k : Fin (m + 1)) x ↦ dist (T^[(k : ℕ)] x) (T^[(k : ℕ)] a) := by
      ext x; rw [bowenDist_succ, Finset.sup'_apply]
    rwa [heq]

section BoundedSpanning

variable {Ω : Type*} [PseudoMetricSpace Ω] [BoundedSpace Ω]

private theorem orbitSpanRange_bddAbove (T : Ω → Ω) (n : ℕ) (A : NonemptyFinset Ω) :
    BddAbove (Set.range fun x : Ω ↦ A.1.inf' A.2 fun a ↦ bowenDist T n x a) := by
  obtain ⟨a₀, ha₀⟩ := A.2
  refine ⟨Metric.diam (Set.univ : Set Ω), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (Finset.inf'_le (fun a ↦ bowenDist T n x a) ha₀).trans (bowenDist_le_diam_univ T n x a₀)

/-- On a bounded pseudometric space, `orbitSpanVal T n A ≤ Metric.diam Set.univ`. -/
theorem orbitSpanVal_le_diam_univ (T : Ω → Ω) (n : ℕ) (A : NonemptyFinset Ω) :
    orbitSpanVal T n A ≤ Metric.diam (Set.univ : Set Ω) := by
  rcases isEmpty_or_nonempty Ω with _ | _
  · rw [orbitSpanVal_def, Set.range_eq_empty, Real.sSup_empty]; exact Metric.diam_nonneg
  · obtain ⟨a₀, ha₀⟩ := A.2
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact (Finset.inf'_le (fun a ↦ bowenDist T n x a) ha₀).trans (bowenDist_le_diam_univ T n x a₀)

/-- On a bounded pseudometric space of diameter at most $1$, `orbitSpanVal T n A ≤ 1`. -/
theorem orbitSpanVal_le_one (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω) (n : ℕ)
    (A : NonemptyFinset Ω) : orbitSpanVal T n A ≤ 1 :=
  (orbitSpanVal_le_diam_univ T n A).trans hdiam

/-- For $r \ge 0$, `orbitSpanVal T n A ≤ r` iff every point has Bowen distance $\le r$ to `A`. -/
theorem orbitSpanVal_le_iff {T : Ω → Ω} {n : ℕ} {A : NonemptyFinset Ω} {r : ℝ} (hr : 0 ≤ r) :
    orbitSpanVal T n A ≤ r ↔ ∀ x : Ω, ∃ a ∈ A.1, bowenDist T n x a ≤ r := by
  rcases isEmpty_or_nonempty Ω with _ | _
  · rw [orbitSpanVal_def, Set.range_eq_empty, Real.sSup_empty]
    exact ⟨fun _ x ↦ isEmptyElim x, fun _ ↦ hr⟩
  · rw [orbitSpanVal_def, csSup_le_iff (orbitSpanRange_bddAbove T n A) (Set.range_nonempty _)]
    refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' A.2 (fun a ↦ bowenDist T n x a)
      exact ⟨a, ha, hmin.symm.trans_le (h _ ⟨x, rfl⟩)⟩
    · rintro _ ⟨x, rfl⟩; obtain ⟨a, ha, hxa⟩ := h x
      exact (Finset.inf'_le (fun b ↦ bowenDist T n x b) ha).trans hxa

/-- Larger nonempty finite subsets have smaller or equal `orbitSpanVal`. -/
theorem orbitSpanVal_anti (T : Ω → Ω) (n : ℕ) {A B : NonemptyFinset Ω} (hAB : A ≤ B) :
    orbitSpanVal T n B ≤ orbitSpanVal T n A :=
  (orbitSpanVal_le_iff (orbitSpanVal_nonneg T n A)).mpr fun x ↦
    let ⟨a, haA, hxa⟩ := (orbitSpanVal_le_iff (orbitSpanVal_nonneg T n A)).mp le_rfl x
    ⟨a, hAB haA, hxa⟩

/-- As the time horizon `n` grows, `orbitSpanVal T n A` is monotone non-decreasing in `ℝ`. -/
theorem orbitSpanVal_monotone_time (T : Ω → Ω) (A : NonemptyFinset Ω) :
    Monotone fun n : ℕ ↦ orbitSpanVal T n A := fun _ n hmn ↦
  (orbitSpanVal_le_iff (orbitSpanVal_nonneg T n A)).mpr fun x ↦
    let ⟨a, ha, hxa⟩ := (orbitSpanVal_le_iff (orbitSpanVal_nonneg T n A)).mp le_rfl x
    ⟨a, ha, (bowenDist_monotone_time T x a hmn).trans hxa⟩

/-- Fibrewise orbit-spanning functor `NonemptyFinset Ω ⥤ UnitScaleCat` at horizon `n`. -/
noncomputable def orbitSpanAtFunctor (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω)
    (n : ℕ) : NonemptyFinset Ω ⥤ UnitScaleCat :=
  Monotone.functor (f := fun A ↦
    mkUnitScale (orbitSpanVal T n A) (orbitSpanVal_nonneg T n A) (orbitSpanVal_le_one hdiam T n A))
    fun _ _ hAB ↦ orbitSpanVal_anti T n hAB

/-- Definitional evaluation of `orbitSpanAtFunctor` on objects. -/
theorem orbitSpanAtFunctor_obj_def (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω)
    (n : ℕ) (A : NonemptyFinset Ω) :
    (orbitSpanAtFunctor hdiam T n).obj A =
      mkUnitScale (orbitSpanVal T n A) (orbitSpanVal_nonneg T n A)
        (orbitSpanVal_le_one hdiam T n A) := rfl

@[simp, grind =] theorem unitScaleVal_orbitSpanAtFunctor_obj
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω) (n : ℕ) (A : NonemptyFinset Ω) :
    unitScaleVal ((orbitSpanAtFunctor hdiam T n).obj A) = orbitSpanVal T n A := rfl

/-- Pointwise right Kan extension functor `UnitScaleCat ⥤ ℝ≥0∞` along `orbitSpanAtFunctor`. -/
noncomputable def closedSpanKanFunctor (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω)
    (n : ℕ) : UnitScaleCat ⥤ ℝ≥0∞ :=
  Monotone.functor
    (f := fun u ↦ ⨅ (A : NonemptyFinset Ω) (_ : u ≤ (orbitSpanAtFunctor hdiam T n).obj A),
      (nonemptyFinsetCardFunctor Ω).obj A)
    fun _ _ huv ↦ le_iInf₂ fun A hA ↦ iInf₂_le A (huv.trans hA)

/-- Definitional evaluation of `closedSpanKanFunctor` on objects. -/
theorem closedSpanKanFunctor_obj_def (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω)
    (n : ℕ) (u : UnitScaleCat) :
    (closedSpanKanFunctor hdiam T n).obj u =
      ⨅ (A : NonemptyFinset Ω) (_ : u ≤ (orbitSpanAtFunctor hdiam T n).obj A),
        (nonemptyFinsetCardFunctor Ω).obj A := rfl

@[simp, grind =] theorem closedSpanKanFunctor_obj (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    (T : Ω → Ω) (n : ℕ) (u : UnitScaleCat) :
    (closedSpanKanFunctor hdiam T n).obj u =
      ⨅ (A : NonemptyFinset Ω) (_ : orbitSpanVal T n A ≤ unitScaleVal u), (A.1.card : ℝ≥0∞) := rfl

/-- Right extension of `nonemptyFinsetCardFunctor Ω` along `orbitSpanAtFunctor hdiam T n`. -/
noncomputable def closedSpanRightExtension (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    (T : Ω → Ω) (n : ℕ) :
    Functor.RightExtension (orbitSpanAtFunctor hdiam T n) (nonemptyFinsetCardFunctor Ω) :=
  Functor.RightExtension.mk (closedSpanKanFunctor hdiam T n)
    { app := fun A ↦ homOfLE (iInf₂_le A
        (le_rfl : (orbitSpanAtFunctor hdiam T n).obj A ≤ (orbitSpanAtFunctor hdiam T n).obj A))
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- `closedSpanRightExtension hdiam T n` is a pointwise right Kan extension. -/
noncomputable def isPointwiseRightKanExtensionClosedSpan
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω) (n : ℕ) :
    (closedSpanRightExtension hdiam T n).IsPointwiseRightKanExtension := fun _ ↦
  { lift := fun s ↦ homOfLE <| le_iInf₂ fun _ hA ↦
      leOfHom (s.π.app (StructuredArrow.mk (homOfLE hA)))
    fac := fun _ _ ↦ Subsingleton.elim _ _
    uniq := fun _ _ _ ↦ Subsingleton.elim _ _ }

/-- `closedSpanKanFunctor hdiam T n` is the right Kan extension along `orbitSpanAtFunctor`. -/
instance instIsRightKanExtensionClosedSpanKanFunctor (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    (T : Ω → Ω) (n : ℕ) :
    (closedSpanKanFunctor hdiam T n).IsRightKanExtension
      (closedSpanRightExtension hdiam T n).hom :=
  (isPointwiseRightKanExtensionClosedSpan hdiam T n).isRightKanExtension

/-- Lower sandwich bound: on a nonempty bounded pseudometric space of diameter $\le 1$, for
$1 \le n$, closed-ball Kan spanning is at most open-ball `pressureTwoFunctor`. -/
theorem closedSpanKanFunctor_le_pressureTwo [Nonempty Ω]
    (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1) (T : Ω → Ω) {n : ℕ} (hn : 1 ≤ n) (e : EpsCat) :
    (closedSpanKanFunctor hdiam T n).obj
      (mkUnitScale (epsVal e) (epsVal_pos e).le (epsVal_le_one e)) ≤
      ((pressureTwoFunctor Ω T).obj e).obj n := by
  rw [closedSpanKanFunctor_obj, unitScaleVal_mkUnitScale, pressureTwoFunctor_obj_obj,
    metricSpanMincard_def, enat_toENNReal_iInf]
  simp_rw [enat_toENNReal_iInf, ENat.toENNReal_coe]
  refine le_iInf₂ fun s hs ↦ ?_
  have ⟨x₀⟩ := ‹Nonempty Ω›
  obtain ⟨a₀, ha₀s, _⟩ := isMetricSpanning_iff.mp hs x₀ (Set.mem_univ x₀)
  let A : NonemptyFinset Ω := ⟨s, ⟨a₀, ha₀s⟩⟩
  refine iInf₂_le A ((orbitSpanVal_le_iff (epsVal_pos e).le).mpr fun x ↦ ?_)
  obtain ⟨a, has, hxa⟩ := isMetricSpanning_iff.mp hs x (Set.mem_univ x)
  exact ⟨a, has, ((mem_bowenBall_iff_bowenDist_lt hn).mp hxa).le⟩

/-- Upper $1/2$-rescaling sandwich bound: for $1 \le n$, open-ball `pressureTwoFunctor` at `e` is
at most closed-ball Kan spanning at `(1 / 2) * epsVal e`. -/
theorem pressureTwo_le_closedSpanKanFunctor_half (hdiam : Metric.diam (Set.univ : Set Ω) ≤ 1)
    (T : Ω → Ω) {n : ℕ} (hn : 1 ≤ n) (e : EpsCat) :
    ((pressureTwoFunctor Ω T).obj e).obj n ≤
      (closedSpanKanFunctor hdiam T n).obj
        (mkUnitScale (min (1 / 2 * epsVal e) 1)
          (le_min (by positivity [epsVal_pos e]) zero_le_one) (min_le_right _ _)) := by
  rw [closedSpanKanFunctor_obj, unitScaleVal_mkUnitScale,
    pressureTwoFunctor_obj_obj, metricSpanMincard_def, enat_toENNReal_iInf]
  simp_rw [enat_toENNReal_iInf, ENat.toENNReal_coe]
  have hhalf : min (1 / 2 * epsVal e) 1 < epsVal e :=
    (min_le_left _ _).trans_lt (by linarith [epsVal_pos e])
  refine le_iInf₂ fun A hA ↦ iInf₂_le A.1 <| isMetricSpanning_iff.mpr fun x _ ↦ ?_
  obtain ⟨a, haA, hxa⟩ :=
    (orbitSpanVal_le_iff (le_min (by positivity [epsVal_pos e]) zero_le_one)).mp hA x
  exact ⟨a, haA, (mem_bowenBall_iff_bowenDist_lt hn).mpr (hxa.trans_lt hhalf)⟩

end BoundedSpanning

/-- On a compact nonempty pseudometric space with continuous `T`, every `(n, ε)`-spanning nonempty
finite subset ($n \ge 1$) has `orbitSpanVal T n A < ε`. -/
theorem orbitSpanVal_lt_of_isMetricSpanning {Ω : Type*} [PseudoMetricSpace Ω] [CompactSpace Ω]
    [Nonempty Ω] {T : Ω → Ω} (hT : Continuous T) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    {A : NonemptyFinset Ω} (hspan : IsMetricSpanning T Set.univ n ε A.1) :
    orbitSpanVal T n A < ε := by
  let g : Ω → ℝ := fun x ↦ A.1.inf' A.2 fun a ↦ bowenDist T n x a
  have hcont_g : Continuous g := by
    have hpi : Continuous (A.1.inf' A.2 fun a x ↦ bowenDist T n x a) :=
      Continuous.finset_inf' A.2 fun a _ ↦ continuous_bowenDist_left hT n a
    have heq : g = A.1.inf' A.2 fun a x ↦ bowenDist T n x a := by ext x; rw [Finset.inf'_apply]
    rwa [heq]
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_g.continuousOn
  obtain ⟨a₀, ha₀A, hx₀a₀⟩ := isMetricSpanning_iff.mp hspan x₀ (Set.mem_univ x₀)
  refine (csSup_le (Set.range_nonempty _) ?_).trans_lt
    ((Finset.inf'_le (fun a ↦ bowenDist T n x₀ a) ha₀A).trans_lt
      ((mem_bowenBall_iff_bowenDist_lt hn).mp hx₀a₀))
  rintro _ ⟨x, rfl⟩; exact hx₀_max (Set.mem_univ x)

end OrbitSpanning

section TentMapCounterexamples

/-- Continuous symmetric tent map $x \mapsto 1 - |2 x - 1|$ on `Set.Icc (0 : ℝ) 1`. -/
def tentUnitInterval (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 - |2 * (x : ℝ) - 1|,
    by
      have : |2 * (x : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
      linarith,
    by linarith [abs_nonneg (2 * (x : ℝ) - 1)]⟩

/-- Definitional unfolding of `tentUnitInterval`. -/
theorem tentUnitInterval_def (x : Set.Icc (0 : ℝ) 1) :
    (tentUnitInterval x : ℝ) = 1 - |2 * (x : ℝ) - 1| := rfl

@[simp, grind =] theorem val_tentUnitInterval (x : Set.Icc (0 : ℝ) 1) :
    (tentUnitInterval x : ℝ) = 1 - |2 * (x : ℝ) - 1| := rfl

/-- Continuity of `tentUnitInterval` on `Set.Icc (0 : ℝ) 1`. -/
theorem continuous_tentUnitInterval : Continuous tentUnitInterval :=
  Continuous.subtype_mk
    (continuous_const.sub ((continuous_const.mul continuous_subtype_val).sub continuous_const).abs)
    _

/-- For $\varepsilon \in (0, 1)$ and $n \ge 1$, the literal `>` spanning infimum on `[0, 1]` under
`tentUnitInterval` collapses to $1$. -/
theorem literalSpanInf_tentUnitInterval_eq_one {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) :
    (⨅ (A : NonemptyFinset (Set.Icc (0 : ℝ) 1)) (_ : ε < orbitSpanVal tentUnitInterval n A),
      (A.1.card : ℝ≥0∞)) = 1 := by
  refine le_antisymm ?_ (le_iInf₂ fun A _ ↦ by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr A.2))
  let A₀ : NonemptyFinset (Set.Icc (0 : ℝ) 1) :=
    ⟨{(0 : Set.Icc (0 : ℝ) 1)}, Finset.singleton_nonempty _⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hdist : 1 ≤ bowenDist tentUnitInterval (m + 1) 1 0 := by
    rw [bowenDist_succ]
    exact (show (1 : ℝ) ≤ dist (tentUnitInterval^[0] (1 : Set.Icc (0 : ℝ) 1))
        (tentUnitInterval^[0] (0 : Set.Icc (0 : ℝ) 1)) by change (1 : ℝ) ≤ |(1 : ℝ) - 0|; norm_num)
      |>.trans (Finset.le_sup'
        (fun k : Fin (m + 1) ↦ dist (tentUnitInterval^[(k : ℕ)] 1) (tentUnitInterval^[(k : ℕ)] 0))
        (Finset.mem_univ 0))
  have hinf : (A₀.1.inf' A₀.2 fun a ↦ bowenDist tentUnitInterval (m + 1) 1 a) =
      bowenDist tentUnitInterval (m + 1) 1 0 := by simp [A₀]
  have hspan_one : 1 ≤ orbitSpanVal tentUnitInterval (m + 1) A₀ :=
    (hinf ▸ hdist).trans (le_csSup (orbitSpanRange_bddAbove tentUnitInterval (m + 1) A₀) ⟨1, rfl⟩)
  exact (iInf₂_le A₀ (hε.2.trans_le hspan_one)).trans_eq (by simp [A₀])

/-- Upper-bound corollary of `literalSpanInf_tentUnitInterval_eq_one`. -/
theorem literalSpanInf_tentUnitInterval_le_one {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ}
    (hn : 1 ≤ n) :
    (⨅ (A : NonemptyFinset (Set.Icc (0 : ℝ) 1)) (_ : ε < orbitSpanVal tentUnitInterval n A),
      (A.1.card : ℝ≥0∞)) ≤ 1 := (literalSpanInf_tentUnitInterval_eq_one hε hn).le

/-- For every $\varepsilon > 0$ and $n \in \mathbb{N}$, the literal `<` separation supremum on
`[0, 1]` under `tentUnitInterval` diverges to `⊤`. -/
theorem literalSepSup_tentUnitInterval_eq_top {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (⨆ (A : Finset (Set.Icc (0 : ℝ) 1)) (_ : orbitSepVal tentUnitInterval n A < ε),
      (A.card : ℝ≥0∞)) = ⊤ := by
  classical
  refine le_antisymm le_top ?_
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun m ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
    ((continuous_bowenDist_left continuous_tentUnitInterval n 0).continuousAt (x := 0)) ε hε
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
  have hr_le_one : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let f : Fin (m + 2) → Set.Icc (0 : ℝ) 1 := fun j ↦
    ⟨(j : ℝ) / ((m : ℝ) + 2) * r, by positivity, by
      have : (j : ℝ) / ((m : ℝ) + 2) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast j.2.le) (by positivity)
      nlinarith⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext <| Nat.cast_injective <|
    (div_left_inj₀ (by positivity)).mp (mul_right_cancel₀ hr_pos.ne' (congrArg Subtype.val hij))
  let A : Finset (Set.Icc (0 : ℝ) 1) := Finset.univ.image f
  have hcard : A.card = m + 2 := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hf0 : f 0 = 0 := Subtype.ext (by simp [f])
  have hne10 : f 1 ≠ f 0 := fun h ↦ absurd (congrArg Fin.val (hf_inj h)) (by norm_num)
  have hdist10 : dist (f 1) 0 < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [f, Fin.val_one, Nat.cast_one, Set.Icc.coe_zero, sub_zero]
    rw [abs_of_pos (by positivity)]
    have h1 : (1 : ℝ) / ((m : ℝ) + 2) * r ≤ r := by
      have : (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      nlinarith
    exact h1.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  have hbowen_lt : bowenDist tentUnitInterval n (f 1) (f 0) < ε := by
    rw [hf0]; have hd := hδ_ball hdist10
    rwa [bowenDist_self, Real.dist_0_eq_abs, abs_of_nonneg (bowenDist_nonneg _ _ _ _)] at hd
  have hsep_lt : orbitSepVal tentUnitInterval n A < ε :=
    (orbitSepVal_le_bowenDist tentUnitInterval n
      (Finset.mem_image_of_mem f (Finset.mem_univ 1))
      (Finset.mem_image_of_mem f (Finset.mem_univ 0)) hne10).trans_lt hbowen_lt
  exact (show (m : ℝ≥0∞) ≤ (A.card : ℝ≥0∞) by rw [hcard]; exact_mod_cast Nat.le_add_right m 2).trans
    (le_iSup₂_of_le A hsep_lt le_rfl)

/-- The two-point nonempty subset $\{1/4, 3/4\} \subset [0, 1]$. -/
noncomputable def quarterThreeQuarterFinset : NonemptyFinset (Set.Icc (0 : ℝ) 1) :=
  ⟨Finset.cons ⟨1 / 4, by norm_num, by norm_num⟩ {⟨3 / 4, by norm_num, by norm_num⟩}
      (Finset.notMem_singleton.mpr fun h ↦ by have hv := congrArg Subtype.val h; norm_num at hv),
    Finset.cons_nonempty _⟩

private theorem mem_quarterThreeQuarterFinset_iff {x : Set.Icc (0 : ℝ) 1} :
    x ∈ quarterThreeQuarterFinset.1 ↔
      x = ⟨1 / 4, by norm_num, by norm_num⟩ ∨ x = ⟨3 / 4, by norm_num, by norm_num⟩ := by
  simp [quarterThreeQuarterFinset]

/-- At $n = 1$, `quarterThreeQuarterFinset` has `orbitSpanVal` equal to $1 / 4$ on `[0, 1]`. -/
theorem orbitSpanVal_one_quarterThreeQuarterFinset :
    orbitSpanVal tentUnitInterval 1 quarterThreeQuarterFinset = 1 / 4 := by
  let q₁ : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  let q₃ : Set.Icc (0 : ℝ) 1 := ⟨3 / 4, by norm_num, by norm_num⟩
  have hmem₁ : q₁ ∈ quarterThreeQuarterFinset.1 :=
    mem_quarterThreeQuarterFinset_iff.mpr (Or.inl rfl)
  have hmem₃ : q₃ ∈ quarterThreeQuarterFinset.1 :=
    mem_quarterThreeQuarterFinset_iff.mpr (Or.inr rfl)
  refine le_antisymm ((orbitSpanVal_le_iff (by norm_num)).mpr fun x ↦ ?_) ?_
  · by_cases hx : (x : ℝ) ≤ 1 / 2
    · refine ⟨q₁, hmem₁, ?_⟩; rw [bowenDist_one]; change |(x : ℝ) - 1 / 4| ≤ 1 / 4
      exact abs_le.mpr ⟨by linarith [x.2.1], by linarith⟩
    · refine ⟨q₃, hmem₃, ?_⟩; rw [bowenDist_one]; change |(x : ℝ) - 3 / 4| ≤ 1 / 4
      exact abs_le.mpr ⟨by linarith, by linarith [x.2.2]⟩
  · have h0 : (quarterThreeQuarterFinset.1.inf' quarterThreeQuarterFinset.2
        fun a ↦ bowenDist tentUnitInterval 1 0 a) = 1 / 4 := by
      refine le_antisymm ((Finset.inf'_le (fun a ↦ bowenDist tentUnitInterval 1 0 a) hmem₁).trans
        (by rw [bowenDist_one]; change |(0 : ℝ) - 1 / 4| ≤ 1 / 4; norm_num)) ?_
      rw [Finset.le_inf'_iff]; intro a ha
      rcases mem_quarterThreeQuarterFinset_iff.mp ha with rfl | rfl <;> rw [bowenDist_one] <;>
        change (1 / 4 : ℝ) ≤ |(0 : ℝ) - _| <;> norm_num
    exact h0 ▸ le_csSup (orbitSpanRange_bddAbove tentUnitInterval 1 quarterThreeQuarterFinset)
      ⟨0, rfl⟩

/-- At $n = 2$, `quarterThreeQuarterFinset` has `orbitSpanVal` at least $1 / 2$. -/
theorem half_le_orbitSpanVal_two_quarterThreeQuarterFinset :
    1 / 2 ≤ orbitSpanVal tentUnitInterval 2 quarterThreeQuarterFinset := by
  let mid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmid : 1 / 2 ≤ (quarterThreeQuarterFinset.1.inf' quarterThreeQuarterFinset.2
      fun a ↦ bowenDist tentUnitInterval 2 mid a) := by
    rw [Finset.le_inf'_iff]; intro a ha
    have hk1 : dist (tentUnitInterval^[1] mid) (tentUnitInterval^[1] a) ≤
        bowenDist tentUnitInterval 2 mid a := by
      rw [bowenDist_succ]
      exact Finset.le_sup'
        (fun k : Fin 2 ↦ dist (tentUnitInterval^[(k : ℕ)] mid) (tentUnitInterval^[(k : ℕ)] a))
        (Finset.mem_univ 1)
    refine le_trans ?_ hk1
    rcases mem_quarterThreeQuarterFinset_iff.mp ha with rfl | rfl <;>
      change (1 / 2 : ℝ) ≤ |1 - |2 * (1 / 2 : ℝ) - 1| - (1 - |2 * _ - 1|)| <;> norm_num
  exact hmid.trans
    (le_csSup (orbitSpanRange_bddAbove tentUnitInterval 2 quarterThreeQuarterFinset) ⟨mid, rfl⟩)

/-- Strict increase `orbitSpanVal tentUnitInterval 1 A < orbitSpanVal tentUnitInterval 2 A` for
`quarterThreeQuarterFinset`. -/
theorem orbitSpanVal_one_lt_two_quarterThreeQuarterFinset :
    orbitSpanVal tentUnitInterval 1 quarterThreeQuarterFinset <
      orbitSpanVal tentUnitInterval 2 quarterThreeQuarterFinset := by
  rw [orbitSpanVal_one_quarterThreeQuarterFinset]
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) / 4 < 1 / 2)
    half_le_orbitSpanVal_two_quarterThreeQuarterFinset

/-- `n ↦ (orbitSpanAtFunctor ... n).obj quarterThreeQuarterFinset` is not monotone into
`UnitScaleCat = [0, 1]ᵒᵖ`. -/
theorem not_monotone_orbitSpanAtFunctor_time :
    ¬ Monotone (fun n : ℕ ↦
      (orbitSpanAtFunctor diam_univ_unitInterval.le tentUnitInterval n).obj
        quarterThreeQuarterFinset) := fun hmono ↦ by
  have hle := hmono (by norm_num : 1 ≤ 2)
  rw [unitScale_le_iff, unitScaleVal_orbitSpanAtFunctor_obj,
    unitScaleVal_orbitSpanAtFunctor_obj] at hle
  exact hle.not_gt orbitSpanVal_one_lt_two_quarterThreeQuarterFinset

/-- The two-point subset $\{0, 1/2\} \subset [0, 1]$. -/
noncomputable def zeroHalfFinset : Finset (Set.Icc (0 : ℝ) 1) :=
  Finset.cons (0 : Set.Icc (0 : ℝ) 1) {⟨1 / 2, by norm_num, by norm_num⟩}
    (Finset.notMem_singleton.mpr fun h ↦ by
      have hv : (0 : ℝ) = 1 / 2 := congrArg Subtype.val h
      norm_num at hv)

private theorem mem_zeroHalfFinset_iff {x : Set.Icc (0 : ℝ) 1} :
    x ∈ zeroHalfFinset ↔ x = 0 ∨ x = ⟨1 / 2, by norm_num, by norm_num⟩ := by
  simp [zeroHalfFinset]

/-- At $n = 1$, `zeroHalfFinset` has `orbitSepVal` equal to $1 / 2$ on `[0, 1]`. -/
theorem orbitSepVal_one_zeroHalfFinset :
    orbitSepVal tentUnitInterval 1 zeroHalfFinset = 1 / 2 := by
  let p₀ : Set.Icc (0 : ℝ) 1 := 0
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmem₀ : p₀ ∈ zeroHalfFinset := mem_zeroHalfFinset_iff.mpr (Or.inl rfl)
  have hmem₁ : p₁ ∈ zeroHalfFinset := mem_zeroHalfFinset_iff.mpr (Or.inr rfl)
  have hne : p₀ ≠ p₁ := fun h ↦ by
    have hv : (0 : ℝ) = 1 / 2 := congrArg Subtype.val h
    norm_num at hv
  refine le_antisymm ?_ ((le_orbitSepVal_iff (by norm_num)).mpr fun x hx y hy hxy ↦ ?_)
  · exact (orbitSepVal_le_bowenDist tentUnitInterval 1 hmem₀ hmem₁ hne).trans_eq <| by
      rw [bowenDist_one]; change |(0 : ℝ) - 1 / 2| = 1 / 2; norm_num
  · rcases mem_zeroHalfFinset_iff.mp hx with rfl | rfl <;>
      rcases mem_zeroHalfFinset_iff.mp hy with rfl | rfl
    · exact absurd rfl hxy
    · rw [bowenDist_one]; change (1 / 2 : ℝ) ≤ |(0 : ℝ) - 1 / 2|; norm_num
    · rw [bowenDist_one]; change (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) - 0|; norm_num
    · exact absurd rfl hxy

/-- At $n = 2$, `zeroHalfFinset` has `orbitSepVal` equal to $1$ on `[0, 1]`. -/
theorem orbitSepVal_two_zeroHalfFinset :
    orbitSepVal tentUnitInterval 2 zeroHalfFinset = 1 := by
  refine le_antisymm (orbitSepVal_le_one diam_univ_unitInterval.le tentUnitInterval 2 _)
    ((le_orbitSepVal_iff le_rfl).mpr fun x hx y hy hxy ↦ ?_)
  have hk1 : dist (tentUnitInterval^[1] x) (tentUnitInterval^[1] y) ≤
      bowenDist tentUnitInterval 2 x y := by
    rw [bowenDist_succ]
    exact Finset.le_sup'
      (fun k : Fin 2 ↦ dist (tentUnitInterval^[(k : ℕ)] x) (tentUnitInterval^[(k : ℕ)] y))
      (Finset.mem_univ 1)
  refine le_trans ?_ hk1
  rcases mem_zeroHalfFinset_iff.mp hx with rfl | rfl <;>
    rcases mem_zeroHalfFinset_iff.mp hy with rfl | rfl
  · exact absurd rfl hxy
  · change (1 : ℝ) ≤ |1 - |2 * (0 : ℝ) - 1| - (1 - |2 * (1 / 2 : ℝ) - 1|)|; norm_num
  · change (1 : ℝ) ≤ |1 - |2 * (1 / 2 : ℝ) - 1| - (1 - |2 * (0 : ℝ) - 1|)|; norm_num
  · exact absurd rfl hxy

/-- Strict increase `orbitSepVal tentUnitInterval 1 A < orbitSepVal tentUnitInterval 2 A` for
`zeroHalfFinset`. -/
theorem orbitSepVal_one_lt_two_zeroHalfFinset :
    orbitSepVal tentUnitInterval 1 zeroHalfFinset <
      orbitSepVal tentUnitInterval 2 zeroHalfFinset := by
  rw [orbitSepVal_one_zeroHalfFinset, orbitSepVal_two_zeroHalfFinset]
  norm_num

/-- `n ↦ (orbitSepAtFunctor ... n).obj zeroHalfFinset` is not monotone into
`UnitScaleCat = [0, 1]ᵒᵖ`. -/
theorem not_monotone_orbitSepAtFunctor_time :
    ¬ Monotone (fun n : ℕ ↦
      (orbitSepAtFunctor diam_univ_unitInterval.le tentUnitInterval n).obj zeroHalfFinset) :=
  fun hmono ↦ by
    have hle := hmono (by norm_num : 1 ≤ 2)
    rw [unitScale_le_iff, unitScaleVal_orbitSepAtFunctor_obj,
      unitScaleVal_orbitSepAtFunctor_obj] at hle
    exact hle.not_gt orbitSepVal_one_lt_two_zeroHalfFinset

end TentMapCounterexamples

end MetricSpanAndSeparationFunctors

section StructuralNaturalTransformations

/-- Pointwise spanning-to-separation bound `P₂(e, n) ≤ P₃(e, n)`. -/
theorem pressureTwo_le_pressureThree (Ω : Type*) [PseudoMetricSpace Ω] (T : Ω → Ω) (e : EpsCat)
    (n : ℕ) : ((pressureTwoFunctor Ω T).obj e).obj n ≤ ((pressureThreeFunctor Ω T).obj e).obj n :=
  ENat.toENNReal_mono (metricSpanMincard_le_metricSepMaxcard T Set.univ n (epsVal_pos e))

/-- Natural transformation $\eta_{2, 3} : \mathcal{P}_2 \Rightarrow \mathcal{P}_3$. -/
noncomputable def etaTwoThree (Ω : Type*) [PseudoMetricSpace Ω] (T : Ω → Ω) :
    pressureTwoFunctor Ω T ⟶ pressureThreeFunctor Ω T :=
  ratesNatTransOfPointwiseLE (pressureTwo_le_pressureThree Ω T)

/-- Pointwise separation-to-halved-spanning bound `P₃(e, n) ≤ P₂(timesEps (1/2) e, n)`. -/
theorem pressureThree_le_pressureTwo_half (Ω : Type*) [PseudoMetricSpace Ω] (T : Ω → Ω)
    (e : EpsCat) (n : ℕ) :
    ((pressureThreeFunctor Ω T).obj e).obj n ≤
      ((timesEps (1 / 2) (by norm_num) ⋙ pressureTwoFunctor Ω T).obj e).obj n := by
  simp only [Functor.comp_obj, pressureThreeFunctor_obj_obj, pressureTwoFunctor_obj_obj,
    epsVal_timesEps_obj]
  rw [min_eq_left (by linarith [epsVal_le_one e]), one_div_mul_eq_div]
  exact ENat.toENNReal_mono (metricSepMaxcard_le_metricSpanMincard_half T Set.univ n (epsVal_pos e))

/-- Natural transformation $\eta_{3, 2} : \mathcal{P}_3 \Rightarrow \mathcal{P}_2 \circ
\times_{1/2}$. -/
noncomputable def etaThreeTwo (Ω : Type*) [PseudoMetricSpace Ω] (T : Ω → Ω) :
    pressureThreeFunctor Ω T ⟶ timesEps (1 / 2) (by norm_num) ⋙ pressureTwoFunctor Ω T :=
  ratesNatTransOfPointwiseLE (pressureThree_le_pressureTwo_half Ω T)

end StructuralNaturalTransformations

end Papers.arxiv_2301_09205
