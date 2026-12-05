module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Giuseppe Ruzzi, Ezio
   Vasselli, "Where Charged Sectors are Localizable: A Viewpoint from Covariant Cohomology",
   arXiv:2306.08449, https://arxiv.org/abs/2306.08449, DOI:
   https://doi.org/10.1007/s00220-023-04919-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Equivalence
public import Papers.arxiv_2306_08449.NetMorphisms

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Equivalence of Covariant 1-Cocycles and Localized Net Morphisms

Formalization of Section 3.3 (, Definition , and the categorical
equivalence between `Z^1_c(\mathcal{A}_K)` and `\Delta_c(\mathcal{A}_K)`) of *Where Charged
Sectors are Localizable: A Viewpoint from Covariant Cohomology* (`arXiv:2306.08449`), under
standard Lean axioms.

## Main declarations

* `CovariantNetMorphism`, `CovariantNetMorphism.transporter_self`,
  `CovariantNetMorphism.star_transporter`, `CovariantNetMorphism.transporter_mem_alg_of_le`
* `MorphismIntertwiner`, `MorphismIntertwiner.id`, `MorphismIntertwiner.comp`,
  `MorphismIntertwiner.star`, `MorphismIntertwiner.norm_app_eq`, `MorphismIntertwiner.ext_at`
* `covariantNetMorphismBanach`, `covariantNetMorphismCStarCategory`,
  `instHasIdentitiesCovariantNetMorphism`, `instCategoryCovariantNetMorphism`,
  `CovariantNetMorphism.IsIrreducible`
* `cocycleToMorphism`, `cocycleToMorphismHom`, `cocycleToMorphismFunctor`,
  `cocycleToMorphismCStarFunctor`
* `morphismToCocycle`, `morphismToCocycleHom`, `morphismToCocycleFunctor`,
  `morphismToCocycleCStarFunctor`
* `morphismToCocycle_cocycleToMorphism`, `cocycleToMorphism_morphismToCocycle`,
  `cocycleCategoryEquivalence`, `cocycleCStarEquivalence`,
  `isIrreducible_cocycleToMorphism_iff`
-/

@[expose] public section

namespace Papers.arxiv_2306_08449

open scoped Papers.arxiv_2306_08449

universe uK uP uH

/-! ### Localized, transportable, and covariant net morphisms (`\Delta_c(\mathcal{A}_K)`) -/

/-- A localized, transportable, and covariant net morphism `ρ ∈ \Delta_c(\mathcal{A}_K)` on an
observable net `net`.

The fields `transporter_mul_rep` and `rep_inner` (together with `intertwine_transporter` on
`MorphismIntertwiner`) make explicit the compatibility and innerness conditions needed for the
category equivalence under factoriality without irreducibility of the observable net. -/
@[ext]
structure CovariantNetMorphism {K : Type uK} {P : Type uP} {H : Type uH}
    [CausalPoset K] [Monoid P] [CausalSymmetry K P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (net : ObservableNet K P H) where
  /-- Family of unital `⋆`-homomorphisms `ρ^(o)_a : \mathcal{A}(a) → \mathcal{A}(K)`. -/
  map : K → ∀ a : K, net.alg a →⋆ₐ[ℂ] (H →L[ℂ] H)
  /-- Global `C^*`-algebra codomain: `ρ^(o)_a(x) ∈ \mathcal{A}(K)`. -/
  map_mem_globalCStar : ∀ {o a : K} (x : net.alg a), map o a x ∈ net.globalCStar
  /-- Compatibility with isotony: `ρ^(o)_{a'}|_{\mathcal{A}(a)} = ρ^(o)_a` for `a ≤ a'`. -/
  map_compat : ∀ {o a a' : K} (h : a ≤ a') (x : net.alg a),
    map o a' ⟨x, net.isotony h x.2⟩ = map o a x
  /-- Localization: `ρ^(o)_a(x) = x` whenever `a ⊥ o`. -/
  map_local : ∀ {o a : K}, CausalPoset.perp a o → ∀ x : net.alg a, map o a x = x
  /-- Charge transporters `v^ρ(o → o')` shifting localization from `o` to `o'`. -/
  transporter : K → K → (H →L[ℂ] H)
  /-- Global von Neumann algebra membership of charge transporters. -/
  transporter_mem_globalVN : ∀ o o' : K, transporter o o' ∈ net.globalVN
  /-- Unitarity of charge transporters. -/
  transporter_mem_unitary : ∀ o o' : K, transporter o o' ∈ unitary (H →L[ℂ] H)
  /-- Roberts composition identity `v(o₂ → o₃) v(o₁ → o₂) = v(o₁ → o₃)`. -/
  transporter_comp : ∀ o₁ o₂ o₃ : K, transporter o₂ o₃ * transporter o₁ o₂ = transporter o₁ o₃
  /-- Intertwining of localized maps by transporters:
  `v(o → o') ρ^(o)_a(x) = ρ^(o')_a(x) v(o → o')`. -/
  transporter_mul_map : ∀ (o o' a : K) (x : net.alg a),
    transporter o o' * map o a x = map o' a x * transporter o o'
  /-- Covariant symmetry representations `U^ρ_o : P →* U(B(H))`. -/
  rep : K → P →* unitary (H →L[ℂ] H)
  /-- Covariance of the net morphism:
  `U^ρ_o(g) ρ^(o)_a(x) U^ρ_o(g)^* = ρ^(o)_{g • a}(α_g(x))`. -/
  covariant_map : ∀ (o a : K) (g : P) (x : net.alg a),
    (rep o g : H →L[ℂ] H) * map o a x * star (rep o g : H →L[ℂ] H) =
      map o (g • a) ⟨net.aut g x, net.aut_mem_alg x.2⟩
  /-- Transport compatibility of covariant representations:
  `v(o → o') U^ρ_o(g) = U^ρ_{o'}(g) v(o → o')`. -/
  transporter_mul_rep : ∀ (o o' : K) (g : P),
    transporter o o' * (rep o g : H →L[ℂ] H) = (rep o' g : H →L[ℂ] H) * transporter o o'
  /-- Innerness of the cocycle defect `U(g)^* U^ρ_o(g) ∈ \mathcal{A}(K)''`. -/
  rep_inner : ∀ (o : K) (g : P), star (net.repOp g) * (rep o g : H →L[ℂ] H) ∈ net.globalVN

namespace CovariantNetMorphism

variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H} (ρ : CovariantNetMorphism net)

theorem map_mem_globalVN {o a : K} (x : net.alg a) : ρ.map o a x ∈ net.globalVN :=
  net.mem_globalVN_of_mem_globalCStar (ρ.map_mem_globalCStar x)
theorem star_transporter_mul (o o' : K) :
    star (ρ.transporter o o') * ρ.transporter o o' = 1 :=
  Unitary.coe_star_mul_self ⟨ρ.transporter o o', ρ.transporter_mem_unitary o o'⟩
theorem transporter_mul_star (o o' : K) :
    ρ.transporter o o' * star (ρ.transporter o o') = 1 :=
  Unitary.coe_mul_star_self ⟨ρ.transporter o o', ρ.transporter_mem_unitary o o'⟩
@[simp] theorem transporter_self (o : K) : ρ.transporter o o = 1 := by
  have h := congrArg (· * star (ρ.transporter o o)) (ρ.transporter_comp o o o)
  simpa only [mul_assoc, ρ.transporter_mul_star, mul_one] using h
@[simp] theorem star_transporter (o o' : K) :
    star (ρ.transporter o o') = ρ.transporter o' o := by
  rw [← one_mul (star (ρ.transporter o o')), ← ρ.transporter_self o,
    ← ρ.transporter_comp o o' o, mul_assoc, ρ.transporter_mul_star, mul_one]
theorem conj_transporter_map (o o' a : K) (x : net.alg a) :
    ρ.transporter o o' * ρ.map o a x * star (ρ.transporter o o') = ρ.map o' a x := by
  rw [ρ.transporter_mul_map o o' a x, mul_assoc, ρ.transporter_mul_star, mul_one]

/-- Local algebra membership of charge transporters: if `o₁ ≤ a` and `o₂ ≤ a`, then
`v^ρ(o₁ → o₂) ∈ \mathcal{A}(a)` by localization and relative Haag duality. -/
theorem transporter_mem_alg_of_le {o₁ o₂ a : K} (h₁ : o₁ ≤ a) (h₂ : o₂ ≤ a) :
    ρ.transporter o₁ o₂ ∈ net.alg a := by
  refine net.mem_alg_of_commute_perp (ρ.transporter_mem_globalVN o₁ o₂) fun c hc C hC => ?_
  have hC₁ : ρ.map o₁ c ⟨C, hC⟩ = C := ρ.map_local (CausalPoset.perp_right_mono hc h₁) ⟨C, hC⟩
  have hC₂ : ρ.map o₂ c ⟨C, hC⟩ = C := ρ.map_local (CausalPoset.perp_right_mono hc h₂) ⟨C, hC⟩
  rw [← hC₁, ρ.transporter_mul_map, hC₂, hC₁]

theorem transporter_mem_globalCStar (o o' : K) : ρ.transporter o o' ∈ net.globalCStar := by
  obtain ⟨p⟩ := CausalPoset.k6_total o o'
  induction p with
  | single b => exact net.mem_globalCStar_of_mem (ρ.transporter_mem_alg_of_le b.d1_le b.d0_le)
  | step b _ ih =>
      rw [← ρ.transporter_comp _ b.d1 b.d0]
      exact mul_mem (net.mem_globalCStar_of_mem (ρ.transporter_mem_alg_of_le b.d1_le b.d0_le)) ih

theorem map_mem_alg_of_le {o o' : K} (ho : o ≤ o') (x : net.alg o') :
    ρ.map o o' x ∈ net.alg o' := by
  refine net.mem_alg_of_commute_perp (ρ.map_mem_globalVN x) fun c hc C hC => ?_
  obtain ⟨d, hdo', hdc⟩ := (CausalPoset.k4 o' c).1 (CausalPoset.perp_symm hc)
  have hd_comm : ρ.map d o' x * ρ.map d c ⟨C, hC⟩ = ρ.map d c ⟨C, hC⟩ * ρ.map d o' x := by
    rw [ρ.map_local (CausalPoset.perp_symm hdo') x, ρ.map_local (CausalPoset.perp_symm hdc) ⟨C, hC⟩]
    exact net.causality_comm (CausalPoset.perp_symm hc) x.2 hC
  have hC_loc : ρ.map o c ⟨C, hC⟩ = C := ρ.map_local (CausalPoset.perp_right_mono hc ho) ⟨C, hC⟩
  have hconj {a : K} (y : net.alg a) := ρ.conj_transporter_map d o a y
  have hid (a b : H →L[ℂ] H) :
      (ρ.transporter d o * a * star (ρ.transporter d o)) *
        (ρ.transporter d o * b * star (ρ.transporter d o)) =
      ρ.transporter d o * (a * b) * star (ρ.transporter d o) := by
    simp only [mul_assoc, ← mul_assoc (star (ρ.transporter d o)), ρ.star_transporter_mul, one_mul]
  rw [← hconj x, ← hC_loc, ← hconj ⟨C, hC⟩, hid, hd_comm, ← hid]

theorem rep_one (o : K) : (ρ.rep o 1 : H →L[ℂ] H) = 1 := by simp
theorem star_rep_mul (o : K) (g : P) :
    star (ρ.rep o g : H →L[ℂ] H) * (ρ.rep o g : H →L[ℂ] H) = 1 :=
  Unitary.coe_star_mul_self (ρ.rep o g)
theorem rep_mul_star (o : K) (g : P) :
    (ρ.rep o g : H →L[ℂ] H) * star (ρ.rep o g : H →L[ℂ] H) = 1 :=
  Unitary.coe_mul_star_self (ρ.rep o g)
theorem rep_mul (o : K) (g h : P) :
    (ρ.rep o (g * h) : H →L[ℂ] H) = (ρ.rep o g : H →L[ℂ] H) * (ρ.rep o h : H →L[ℂ] H) := by
  simp

end CovariantNetMorphism

/-! ### Intertwiners and the $C^*$-category `\Delta_c(\mathcal{A}_K)` -/

/-- An intertwiner `t ∈ (ρ, γ)` between covariant net morphisms `ρ` and `γ` (`Definition c:6`),
given by a local field `o ↦ t_o ∈ \mathcal{A}(o)` intertwining the localized maps, covariant
representations, and charge transporters. -/
@[ext]
structure MorphismIntertwiner {K : Type uK} {P : Type uP} {H : Type uH}
    [CausalPoset K] [Monoid P] [CausalSymmetry K P]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {net : ObservableNet K P H} (ρ γ : CovariantNetMorphism net) where
  /-- Local operator component `t_o ∈ \mathcal{A}(o)`. -/
  app : K → (H →L[ℂ] H)
  /-- Local algebra membership `t_o ∈ \mathcal{A}(o)`. -/
  mem_alg : ∀ o : K, app o ∈ net.alg o
  /-- Intertwining with the localized maps `t_o ρ^(o)_a(x) = γ^(o)_a(x) t_o`. -/
  intertwine_map : ∀ (o a : K) (x : net.alg a), app o * ρ.map o a x = γ.map o a x * app o
  /-- Intertwining with the covariant representations `t_o U^ρ_o(g) = U^γ_o(g) t_o`. -/
  intertwine_rep : ∀ (o : K) (g : P),
    app o * (ρ.rep o g : H →L[ℂ] H) = (γ.rep o g : H →L[ℂ] H) * app o
  /-- Intertwining with the charge transporters `t_o v^ρ(a → o) = v^γ(a → o) t_a`. -/
  intertwine_transporter : ∀ (a o : K),
    app o * ρ.transporter a o = γ.transporter a o * app a

namespace MorphismIntertwiner

variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H} {ρ γ : CovariantNetMorphism net}

theorem app_eq_conj_transporter (t : MorphismIntertwiner ρ γ) (a o : K) :
    t.app o = γ.transporter a o * t.app a * star (ρ.transporter a o) := by
  rw [← t.intertwine_transporter a o, mul_assoc, ρ.transporter_mul_star, mul_one]

/-- Every morphism intertwiner `t` has constant operator norm across `K`. -/
theorem norm_app_eq (t : MorphismIntertwiner ρ γ) (a o : K) : ‖t.app a‖ = ‖t.app o‖ := by
  rw [t.app_eq_conj_transporter a o,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (ρ.transporter_mem_unitary a o)),
    CStarRing.norm_mem_unitary_mul _ (γ.transporter_mem_unitary a o)]

/-- Two morphism intertwiners `t, s ∈ (ρ, γ)` agreeing at a single region `o` are equal. -/
theorem ext_at (o : K) {t s : MorphismIntertwiner ρ γ} (h : t.app o = s.app o) : t = s := by
  ext a; rw [t.app_eq_conj_transporter o a, s.app_eq_conj_transporter o a, h]

end MorphismIntertwiner

section AlgebraicAndBanach
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H} {ρ γ : CovariantNetMorphism net}

/-- Zero intertwiner `(0)_o = 0` between covariant net morphisms. -/
scoped instance instZeroMorphismIntertwiner : Zero (MorphismIntertwiner ρ γ) :=
  ⟨⟨fun _ => 0, fun _ => zero_mem _, fun _ _ _ => by simp, fun _ _ => by simp,
    fun _ _ => by simp⟩⟩
/-- Pointwise sum of morphism intertwiners. -/
scoped instance instAddMorphismIntertwiner : Add (MorphismIntertwiner ρ γ) :=
  ⟨fun t s => ⟨fun o => t.app o + s.app o, fun o => add_mem (t.mem_alg o) (s.mem_alg o),
    fun o a x => by simp only [add_mul, mul_add, t.intertwine_map, s.intertwine_map],
    fun o g => by simp only [add_mul, mul_add, t.intertwine_rep, s.intertwine_rep],
    fun a o => by simp only [add_mul, mul_add, t.intertwine_transporter, s.intertwine_transporter]⟩⟩
/-- Pointwise negation of a morphism intertwiner. -/
scoped instance instNegMorphismIntertwiner : Neg (MorphismIntertwiner ρ γ) :=
  ⟨fun t => ⟨fun o => -t.app o, fun o => neg_mem (t.mem_alg o),
    fun o a x => by simp only [neg_mul, mul_neg, t.intertwine_map],
    fun o g => by simp only [neg_mul, mul_neg, t.intertwine_rep],
    fun a o => by simp only [neg_mul, mul_neg, t.intertwine_transporter]⟩⟩
/-- Complex scalar multiplication on morphism intertwiners. -/
scoped instance instSMulMorphismIntertwiner : SMul ℂ (MorphismIntertwiner ρ γ) :=
  ⟨fun c t => ⟨fun o => c • t.app o, fun o => SMulMemClass.smul_mem c (t.mem_alg o),
    fun o a x => by simp only [smul_mul_assoc, mul_smul_comm, t.intertwine_map],
    fun o g => by simp only [smul_mul_assoc, mul_smul_comm, t.intertwine_rep],
    fun a o => by simp only [smul_mul_assoc, mul_smul_comm, t.intertwine_transporter]⟩⟩
/-- Additive commutative group structure on `MorphismIntertwiner ρ γ`. -/
scoped instance instAddCommGroupMorphismIntertwiner : AddCommGroup (MorphismIntertwiner ρ γ) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
/-- Complex module structure on `MorphismIntertwiner ρ γ`. -/
scoped instance instModuleMorphismIntertwiner : Module ℂ (MorphismIntertwiner ρ γ) where
  one_smul _ := by ext; exact one_smul ℂ _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul ℂ _

@[simp] theorem MorphismIntertwiner.zero_app (o : K) :
    (0 : MorphismIntertwiner ρ γ).app o = 0 := rfl
@[simp] theorem MorphismIntertwiner.add_app (t s : MorphismIntertwiner ρ γ) (o : K) :
    (t + s).app o = t.app o + s.app o := rfl
@[simp] theorem MorphismIntertwiner.neg_app (t : MorphismIntertwiner ρ γ) (o : K) :
    (-t).app o = -t.app o := rfl
@[simp] theorem MorphismIntertwiner.sub_app (t s : MorphismIntertwiner ρ γ) (o : K) :
    (t - s).app o = t.app o - s.app o := by
  rw [sub_eq_add_neg, MorphismIntertwiner.add_app, MorphismIntertwiner.neg_app, ← sub_eq_add_neg]
@[simp] theorem MorphismIntertwiner.smul_app (c : ℂ) (t : MorphismIntertwiner ρ γ) (o : K) :
    (c • t).app o = c • t.app o := rfl
@[simp] theorem MorphismIntertwiner.sum_app {ι : Type*} (s : Finset ι)
    (f : ι → MorphismIntertwiner ρ γ) (o : K) :
    (∑ i ∈ s, f i).app o = ∑ i ∈ s, (f i).app o := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert _ _ hi ih => simp [Finset.sum_insert hi, ih]

/-- Operator norm `‖t‖ := ‖t_{o₀}‖` at the basepoint `o₀`, independent of the choice of `o₀`. -/
noncomputable scoped instance instNormMorphismIntertwiner : Norm (MorphismIntertwiner ρ γ) where
  norm t := ‖t.app CausalPoset.nonempty.some‖

theorem MorphismIntertwiner.norm_def_at (t : MorphismIntertwiner ρ γ) (o : K) :
    ‖t‖ = ‖t.app o‖ := t.norm_app_eq CausalPoset.nonempty.some o

theorem MorphismIntertwiner.normedSpaceCore (ρ γ : CovariantNetMorphism net) :
    NormedSpace.Core ℂ (MorphismIntertwiner ρ γ) where
  norm_nonneg t := norm_nonneg (t.app CausalPoset.nonempty.some)
  norm_smul c t := by
    simpa [MorphismIntertwiner.norm_def_at _ CausalPoset.nonempty.some] using norm_smul c _
  norm_triangle t s := by
    simpa [MorphismIntertwiner.norm_def_at _ CausalPoset.nonempty.some] using
      norm_add_le (t.app CausalPoset.nonempty.some) (s.app CausalPoset.nonempty.some)
  norm_eq_zero_iff t :=
    ⟨fun h => MorphismIntertwiner.ext_at CausalPoset.nonempty.some (norm_eq_zero.mp h),
     fun h => by subst h; simp [MorphismIntertwiner.norm_def_at _ CausalPoset.nonempty.some]⟩

/-- Normed additive commutative group structure on `MorphismIntertwiner ρ γ`. -/
noncomputable scoped instance instNormedAddCommGroupMorphismIntertwiner :
    NormedAddCommGroup (MorphismIntertwiner ρ γ) :=
  fast_instance% NormedAddCommGroup.ofCore (MorphismIntertwiner.normedSpaceCore ρ γ)
/-- Complex normed space structure on `MorphismIntertwiner ρ γ`. -/
noncomputable scoped instance instNormedSpaceMorphismIntertwiner :
    NormedSpace ℂ (MorphismIntertwiner ρ γ) :=
  fast_instance% NormedSpace.ofCore (MorphismIntertwiner.normedSpaceCore ρ γ)

noncomputable scoped instance instCompleteSpaceMorphismIntertwiner :
    CompleteSpace (MorphismIntertwiner ρ γ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF => ?_
  have hcauchy_at : ∀ o : K, CauchySeq (fun n => (F n).app o) := fun o =>
    Metric.cauchySeq_iff.mpr fun ε hε =>
      let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hF ε hε
      ⟨N, fun m hm n hn => by
        simpa only [dist_eq_norm, MorphismIntertwiner.norm_def_at (F m - F n) o,
          MorphismIntertwiner.sub_app] using hN m hm n hn⟩
  choose L hL using fun o => cauchySeq_tendsto_of_complete (hcauchy_at o)
  have hmem : ∀ o : K, L o ∈ net.alg o := fun o => (net.alg o).isClosed.mem_of_tendsto (hL o)
    (Filter.Eventually.of_forall fun n => (F n).mem_alg o)
  have hlim : ∀ {a b : K} {x y : H →L[ℂ] H}, (∀ n, (F n).app a * x = y * (F n).app b) →
      L a * x = y * L b := fun h => tendsto_nhds_unique
    ((((continuous_id.mul continuous_const).tendsto _).comp (hL _)).congr h)
    (((continuous_const.mul continuous_id).tendsto _).comp (hL _))
  refine ⟨⟨L, hmem, fun o a x => hlim fun n => (F n).intertwine_map o a x,
    fun o g => hlim fun n => (F n).intertwine_rep o g,
    fun a o => hlim fun n => (F n).intertwine_transporter a o⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [MorphismIntertwiner.norm_def_at _ CausalPoset.nonempty.some, MorphismIntertwiner.sub_app]
    using tendsto_iff_norm_sub_tendsto_zero.mp (hL CausalPoset.nonempty.some)

end AlgebraicAndBanach

namespace MorphismIntertwiner

variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H} {η ρ γ δ : CovariantNetMorphism net}

/-- Identity intertwiner `(1_ρ)_o = 1_{\mathcal{H}}`. -/
def id (ρ : CovariantNetMorphism net) : MorphismIntertwiner ρ ρ :=
  ⟨fun _ => 1, fun _ => one_mem _, fun _ _ _ => by simp, fun _ _ => by simp,
    fun _ _ => by simp⟩
@[simp] theorem id_app (ρ : CovariantNetMorphism net) (o : K) : (id ρ).app o = 1 := rfl

/-- Composition of morphism intertwiners `(s.comp t)_o = s_o * t_o`. -/
def comp (s : MorphismIntertwiner γ δ) (t : MorphismIntertwiner ρ γ) :
    MorphismIntertwiner ρ δ where
  app o := s.app o * t.app o; mem_alg o := mul_mem (s.mem_alg o) (t.mem_alg o)
  intertwine_map _ _ _ := by
    rw [mul_assoc, t.intertwine_map, ← mul_assoc, s.intertwine_map, mul_assoc]
  intertwine_rep _ _ := by
    rw [mul_assoc, t.intertwine_rep, ← mul_assoc, s.intertwine_rep, mul_assoc]
  intertwine_transporter _ _ := by
    rw [mul_assoc, t.intertwine_transporter, ← mul_assoc, s.intertwine_transporter, mul_assoc]

@[simp] theorem comp_app (s : MorphismIntertwiner γ δ) (t : MorphismIntertwiner ρ γ) (o : K) :
    (s.comp t).app o = s.app o * t.app o := rfl
@[simp] theorem id_comp (t : MorphismIntertwiner ρ γ) : (id γ).comp t = t := by ext; simp
@[simp] theorem comp_id (t : MorphismIntertwiner ρ γ) : t.comp (id ρ) = t := by ext; simp
theorem comp_assoc (r : MorphismIntertwiner γ δ) (s : MorphismIntertwiner ρ γ)
    (t : MorphismIntertwiner η ρ) : (r.comp s).comp t = r.comp (s.comp t) := by
  ext; simp [mul_assoc]
@[simp] theorem zero_comp (t : MorphismIntertwiner ρ γ) :
    (0 : MorphismIntertwiner γ δ).comp t = 0 := by ext; simp
@[simp] theorem comp_zero (s : MorphismIntertwiner γ δ) :
    s.comp (0 : MorphismIntertwiner ρ γ) = 0 := by ext; simp
@[simp] theorem add_comp (s₁ s₂ : MorphismIntertwiner γ δ) (t : MorphismIntertwiner ρ γ) :
    (s₁ + s₂).comp t = s₁.comp t + s₂.comp t := by ext; simp [add_mul]
@[simp] theorem comp_add (s : MorphismIntertwiner γ δ) (t₁ t₂ : MorphismIntertwiner ρ γ) :
    s.comp (t₁ + t₂) = s.comp t₁ + s.comp t₂ := by ext; simp [mul_add]
@[simp] theorem neg_comp (s : MorphismIntertwiner γ δ) (t : MorphismIntertwiner ρ γ) :
    (-s).comp t = -s.comp t := by ext; simp
@[simp] theorem comp_neg (s : MorphismIntertwiner γ δ) (t : MorphismIntertwiner ρ γ) :
    s.comp (-t) = -s.comp t := by ext; simp
@[simp] theorem sub_comp (s₁ s₂ : MorphismIntertwiner γ δ) (t : MorphismIntertwiner ρ γ) :
    (s₁ - s₂).comp t = s₁.comp t - s₂.comp t := by ext; simp [sub_mul]
@[simp] theorem comp_sub (s : MorphismIntertwiner γ δ) (t₁ t₂ : MorphismIntertwiner ρ γ) :
    s.comp (t₁ - t₂) = s.comp t₁ - s.comp t₂ := by ext; simp [mul_sub]
@[simp] theorem smul_comp (c : ℂ) (s : MorphismIntertwiner γ δ) (t : MorphismIntertwiner ρ γ) :
    (c • s).comp t = c • s.comp t := by ext; simp
@[simp] theorem comp_smul (c : ℂ) (s : MorphismIntertwiner γ δ) (t : MorphismIntertwiner ρ γ) :
    s.comp (c • t) = c • s.comp t := by ext; simp

/-- Adjoint morphism intertwiner `(t^*)_o = (t_o)^*` from `γ` to `ρ`. -/
noncomputable def star (t : MorphismIntertwiner ρ γ) : MorphismIntertwiner γ ρ where
  app o := Star.star (t.app o)
  mem_alg o := star_mem (t.mem_alg o)
  intertwine_map o a x := by
    have h := congrArg Star.star (t.intertwine_map o a (Star.star x))
    simpa only [star_mul, map_star, star_star] using h.symm
  intertwine_rep o g := by
    have h := congrArg (Star.star (γ.rep o g : H →L[ℂ] H) * · *
      Star.star (ρ.rep o g : H →L[ℂ] H)) (t.intertwine_rep o g)
    simp only [mul_assoc, ρ.rep_mul_star, mul_one] at h
    rw [← mul_assoc (Star.star _), γ.star_rep_mul, one_mul] at h
    simpa only [star_mul, star_star] using congrArg Star.star h
  intertwine_transporter a o := by
    have h := congrArg Star.star (t.intertwine_transporter o a)
    simpa only [star_mul, ρ.star_transporter, γ.star_transporter] using h.symm

@[simp] theorem star_app (t : MorphismIntertwiner ρ γ) (o : K) :
    t.star.app o = Star.star (t.app o) := rfl
@[simp] theorem star_id (ρ : CovariantNetMorphism net) : (id ρ).star = id ρ := by ext; simp
@[simp] theorem star_involutive (t : MorphismIntertwiner ρ γ) : t.star.star = t := by ext; simp
@[simp] theorem star_zero : (0 : MorphismIntertwiner ρ γ).star = 0 := by ext; simp
@[simp] theorem star_add (t s : MorphismIntertwiner ρ γ) :
    (t + s).star = t.star + s.star := by ext; simp
@[simp] theorem star_neg (t : MorphismIntertwiner ρ γ) : (-t).star = -t.star := by ext; simp
@[simp] theorem star_sub (t s : MorphismIntertwiner ρ γ) :
    (t - s).star = t.star - s.star := by ext; simp
@[simp] theorem star_smul (c : ℂ) (t : MorphismIntertwiner ρ γ) :
    (c • t).star = Star.star c • t.star := by ext; simp
@[simp] theorem star_comp (s : MorphismIntertwiner γ δ) (t : MorphismIntertwiner ρ γ) :
    (s.comp t).star = t.star.comp s.star := by ext; simp
theorem norm_comp_le (s : MorphismIntertwiner γ δ) (t : MorphismIntertwiner ρ γ) :
    ‖s.comp t‖ ≤ ‖s‖ * ‖t‖ := by
  simp only [norm_def_at _ CausalPoset.nonempty.some, comp_app]; exact norm_mul_le _ _
@[simp] theorem norm_star (t : MorphismIntertwiner ρ γ) : ‖t.star‖ = ‖t‖ := by
  simp only [norm_def_at _ CausalPoset.nonempty.some, star_app]; exact _root_.norm_star _
theorem norm_star_comp_self (t : MorphismIntertwiner ρ γ) : ‖t.star.comp t‖ = ‖t‖ ^ 2 := by
  simp only [norm_def_at _ CausalPoset.nonempty.some, comp_app, star_app, sq]
  exact CStarRing.norm_star_mul_self

end MorphismIntertwiner

section CategoryStructure
open CategoryTheory
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Monoid P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Banach $*$-category underlying `\Delta_c(\mathcal{A}_K)`. -/
noncomputable def covariantNetMorphismBanach (net : ObservableNet K P H) :
    BanachStarCategory.{max uK uP uH, max uK uH} where
  Obj := CovariantNetMorphism net; Hom := MorphismIntertwiner
  instNormedAddCommGroup _ _ := instNormedAddCommGroupMorphismIntertwiner
  instNormedSpace _ _ := instNormedSpaceMorphismIntertwiner
  instCompleteSpace _ _ := instCompleteSpaceMorphismIntertwiner
  comp := MorphismIntertwiner.comp; comp_assoc := MorphismIntertwiner.comp_assoc
  add_comp := MorphismIntertwiner.add_comp; comp_add := MorphismIntertwiner.comp_add
  smul_comp := MorphismIntertwiner.smul_comp; comp_smul := MorphismIntertwiner.comp_smul
  norm_comp_le := MorphismIntertwiner.norm_comp_le
  starHom := MorphismIntertwiner.star; starHom_involutive := MorphismIntertwiner.star_involutive
  starHom_add := MorphismIntertwiner.star_add; starHom_smul := MorphismIntertwiner.star_smul
  starHom_comp := MorphismIntertwiner.star_comp

/-- The unital $C^*$-category `\Delta_c(\mathcal{A}_K)` of localized, transportable, and
covariant net morphisms. -/
noncomputable def covariantNetMorphismCStarCategory (net : ObservableNet K P H) :
    CStarCategory.{max uK uP uH, max uK uH} :=
  CStarCategory.ofSpectrumNonneg (covariantNetMorphismBanach net)
    (fun t => MorphismIntertwiner.norm_star_comp_self t)
    (fun {ρ _} t => by
      intro _ _ z hz
      let B := covariantNetMorphismBanach net
      let _ : PartialOrder (B.Hom ρ ρ) := CStarAlgebra.spectralOrder _
      let _ : StarOrderedRing (B.Hom ρ ρ) := CStarAlgebra.spectralOrderedRing _
      let o : K := CausalPoset.nonempty.some
      let ev : B.Hom ρ ρ →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
        { toFun := fun s => s.app o
          map_zero' := MorphismIntertwiner.zero_app o
          map_add' := fun s₁ s₂ => MorphismIntertwiner.add_app s₁ s₂ o
          map_smul' := fun c s => MorphismIntertwiner.smul_app c s o
          map_mul' := fun s₁ s₂ => MorphismIntertwiner.comp_app s₁ s₂ o
          map_star' := fun s => MorphismIntertwiner.star_app s o }
      have hinj : Function.Injective ev := fun _ _ h => MorphismIntertwiner.ext_at o h
      let ss : B.Hom ρ ρ := B.comp (B.starHom t) t
      have hpos : 0 ≤ ss := (NonUnitalStarAlgHom.map_le_map_iff ev hinj).mp
        (by rw [map_zero]; exact star_mul_self_nonneg (t.app o))
      have hpos_u : 0 ≤ (ss : Unitization ℂ (B.Hom ρ ρ)) := Unitization.inr_nonneg_iff.mpr hpos
      have hre : z = (z.re : ℂ) := (IsSelfAdjoint.of_nonneg hpos_u).mem_spectrum_eq_re hz
      exact ⟨z.re, spectrum_nonneg_of_nonneg hpos_u (by
        rw [← spectrum.algebraMap_mem_iff ℂ]; exact hre ▸ hz), hre.symm⟩)

@[simp] theorem covariantNetMorphismCStarCategory_obj (net : ObservableNet K P H) :
    (covariantNetMorphismCStarCategory net).Obj = CovariantNetMorphism net := rfl
@[simp] theorem covariantNetMorphismCStarCategory_hom (net : ObservableNet K P H)
    (ρ γ : CovariantNetMorphism net) :
    (covariantNetMorphismCStarCategory net).Hom ρ γ = MorphismIntertwiner ρ γ := rfl
@[simp] theorem covariantNetMorphismCStarCategory_comp (net : ObservableNet K P H)
    {ρ γ δ : CovariantNetMorphism net}
    (s : MorphismIntertwiner γ δ) (t : MorphismIntertwiner ρ γ) :
    (covariantNetMorphismCStarCategory net).comp s t = s.comp t := rfl
@[simp] theorem covariantNetMorphismCStarCategory_starHom (net : ObservableNet K P H)
    {ρ γ : CovariantNetMorphism net} (t : MorphismIntertwiner ρ γ) :
    (covariantNetMorphismCStarCategory net).starHom t = t.star := rfl

/-- Canonical `HasIdentities` instance on `covariantNetMorphismCStarCategory net`. -/
scoped instance instHasIdentitiesCovariantNetMorphism (net : ObservableNet K P H) :
    (covariantNetMorphismCStarCategory net).HasIdentities where
  idObj := MorphismIntertwiner.id; idObj_comp := MorphismIntertwiner.id_comp
  comp_idObj := MorphismIntertwiner.comp_id

@[simp] theorem covariantNetMorphismCStarCategory_idObj (net : ObservableNet K P H)
    (ρ : CovariantNetMorphism net) :
    (covariantNetMorphismCStarCategory net).idObj ρ = MorphismIntertwiner.id ρ := rfl

/-- Mathlib `CategoryTheory.Category` instance on `CovariantNetMorphism net`, with
categorical composition `(f ≫ g).app o = g.app o * f.app o`. -/
scoped instance instCategoryCovariantNetMorphism (net : ObservableNet K P H) :
    CategoryTheory.Category.{max uK uH, max uK uP uH} (CovariantNetMorphism net) where
  Hom ρ γ := MorphismIntertwiner ρ γ; id ρ := MorphismIntertwiner.id ρ; comp f g := g.comp f
  id_comp f := MorphismIntertwiner.comp_id f; comp_id f := MorphismIntertwiner.id_comp f
  assoc f g h := (MorphismIntertwiner.comp_assoc h g f).symm

theorem morphism_category_hom_def {net : ObservableNet K P H} (ρ γ : CovariantNetMorphism net) :
    (ρ ⟶ γ) = MorphismIntertwiner ρ γ := rfl
@[simp] theorem morphism_category_id_app {net : ObservableNet K P H}
    (ρ : CovariantNetMorphism net) (o : K) : ((𝟙 ρ : MorphismIntertwiner ρ ρ)).app o = 1 := rfl
@[simp] theorem morphism_category_comp_app {net : ObservableNet K P H}
    {ρ γ δ : CovariantNetMorphism net} (f : ρ ⟶ γ) (g : γ ⟶ δ) (o : K) :
    (f ≫ g).app o = g.app o * f.app o := rfl

/-- An object `ρ` of `\Delta_c(\mathcal{A}_K)` is irreducible if
`(ρ, ρ) = \mathbb{C} \cdot 1_ρ`. -/
def CovariantNetMorphism.IsIrreducible {net : ObservableNet K P H}
    (ρ : CovariantNetMorphism net) : Prop :=
  ∀ t : MorphismIntertwiner ρ ρ, ∃ c : ℂ, t = c • MorphismIntertwiner.id ρ
theorem CovariantNetMorphism.isIrreducible_def {net : ObservableNet K P H}
    (ρ : CovariantNetMorphism net) :
    ρ.IsIrreducible = (∀ t : MorphismIntertwiner ρ ρ, ∃ c : ℂ, t = c • MorphismIntertwiner.id ρ) :=
  rfl
@[simp] theorem CovariantNetMorphism.isIrreducible_iff {net : ObservableNet K P H}
    (ρ : CovariantNetMorphism net) :
    ρ.IsIrreducible ↔ ∀ t : MorphismIntertwiner ρ ρ, ∃ c : ℂ, t = c • MorphismIntertwiner.id ρ :=
  Iff.rfl

end CategoryStructure

/-! ### Category equivalence between `Z^1_c(\mathcal{A}_K)` and `\Delta_c(\mathcal{A}_K)` -/

section Equivalence
open CategoryTheory
variable {K : Type uK} {P : Type uP} {H : Type uH}
  [CausalPoset K] [Group P] [CausalSymmetry K P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {net : ObservableNet K P H}

/-- Forward functor on objects: the localized, transportable, covariant net morphism
associated to a covariant 1-cocycle `X`. -/
noncomputable def cocycleToMorphism (X : CovariantCocycle net) : CovariantNetMorphism net where
  map o a :=
    { toFun := fun x => X.rhoAt o a x, map_one' := X.rhoAt_one o a
      map_mul' := fun x y => X.rhoAt_mul o a x y, map_zero' := X.rhoAt_zero o a
      map_add' := fun x y => X.rhoAt_add o a x y
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        change X.rhoAt o a (r • 1) = r • (1 : H →L[ℂ] H); rw [X.rhoAt_smul, X.rhoAt_one]
      map_star' := fun x => X.rhoAt_star o a x }
  map_mem_globalCStar x := X.rhoAt_mem_globalCStar _ x.2
  map_compat h x := X.rhoAt_eq_of_le h x.2
  map_local h x := X.rhoAt_eq_self_of_perp h x.2
  transporter := X.transporter
  transporter_mem_globalVN := X.transporter_mem_globalVN
  transporter_mem_unitary := X.transporter_mem_unitary
  transporter_comp o₁ o₂ o₃ := X.transporter_comp o₁ o₂ o₃
  transporter_mul_map o o' a x := X.transporter_mul_rhoAt o o' a x
  rep := X.covRepHom
  covariant_map o a g x := X.conj_covRep_rhoAt o g x.2
  transporter_mul_rep o o' g := X.transporter_mul_covRep o o' g
  rep_inner o g := by
    simp only [CovariantCocycle.coe_covRepHom, CovariantCocycle.covRep_def]
    rw [← mul_assoc, ← mul_assoc (star (net.repOp g)), ← ObservableNet.autInv_def]
    exact mul_mem (net.autInv_mem_globalVN (X.transporter_mem_globalVN (g • o) o))
      (net.mem_globalVN_of_mem (X.vertexOp_mem_alg o g))

@[simp] theorem cocycleToMorphism_map (X : CovariantCocycle net) (o a : K) (x : net.alg a) :
    (cocycleToMorphism X).map o a x = X.rhoAt o a x := rfl
@[simp] theorem cocycleToMorphism_transporter (X : CovariantCocycle net) (o o' : K) :
    (cocycleToMorphism X).transporter o o' = X.transporter o o' := rfl
@[simp] theorem cocycleToMorphism_rep (X : CovariantCocycle net) (o : K) (g : P) :
    ((cocycleToMorphism X).rep o g : H →L[ℂ] H) = X.covRep o g := rfl

/-- Forward functor on intertwiners: every cocycle intertwiner `t ∈ (X, Y)` induces a morphism
intertwiner `t ∈ (cocycleToMorphism X, cocycleToMorphism Y)`. -/
def cocycleToMorphismHom {X Y : CovariantCocycle net} (t : Intertwiner X Y) :
    MorphismIntertwiner (cocycleToMorphism X) (cocycleToMorphism Y) where
  app := t.app; mem_alg := t.mem_alg
  intertwine_map o _ x := t.app_mul_rhoAt o x.2
  intertwine_rep o g := t.app_mul_covRep o g
  intertwine_transporter a o := t.intertwine_transporter a o
@[simp] theorem cocycleToMorphismHom_app {X Y : CovariantCocycle net} (t : Intertwiner X Y)
    (o : K) : (cocycleToMorphismHom t).app o = t.app o := rfl

/-- Covariant functor `Z^1_c(\mathcal{A}_K) ⥤ \Delta_c(\mathcal{A}_K)`. -/
noncomputable def cocycleToMorphismFunctor :
    CovariantCocycle net ⥤ CovariantNetMorphism net where
  obj := cocycleToMorphism; map := cocycleToMorphismHom
  map_id _ := MorphismIntertwiner.ext (funext fun _ => rfl)
  map_comp _ _ := MorphismIntertwiner.ext (funext fun _ => rfl)

/-- Unital $C^*$-functor `Z^1_c(\mathcal{A}_K) → \Delta_c(\mathcal{A}_K)`. -/
noncomputable def cocycleToMorphismCStarFunctor :
    CStarFunctor (covariantCocycleCStarCategory net)
      (covariantNetMorphismCStarCategory net) where
  obj := cocycleToMorphism; map := cocycleToMorphismHom
  map_add _ _ := MorphismIntertwiner.ext (funext fun _ => rfl)
  map_smul _ _ := MorphismIntertwiner.ext (funext fun _ => rfl)
  map_comp _ _ := MorphismIntertwiner.ext (funext fun _ => rfl)
  map_starHom _ := MorphismIntertwiner.ext (funext fun _ => rfl)

theorem isUnital_cocycleToMorphismCStarFunctor :
    (cocycleToMorphismCStarFunctor (net := net)).IsUnitalFunctor := fun _ =>
  MorphismIntertwiner.ext (funext fun _ => rfl)

/-- Backward functor on objects with fixed pole `pole : K`: the covariant 1-cocycle
`X_b(g) := U(g)^* v^ρ(pole → g • ∂₀ b) U^ρ_{pole}(g) v^ρ(∂₁ b → pole)`. -/
noncomputable def morphismToCocycle (pole : K) (ρ : CovariantNetMorphism net) :
    CovariantCocycle net where
  op g b := star (net.repOp g) * ρ.transporter pole (g • b.d0) * (ρ.rep pole g : H →L[ℂ] H) *
    ρ.transporter b.d1 pole
  op_mem_alg g b := by
    refine net.mem_alg_of_commute_perp ?_ fun c hc A hA => ?_
    · have hfact :
          star (net.repOp g) * ρ.transporter pole (g • b.d0) * (ρ.rep pole g : H →L[ℂ] H) *
              ρ.transporter b.d1 pole =
            net.autInv g (ρ.transporter pole (g • b.d0)) *
              (star (net.repOp g) * (ρ.rep pole g : H →L[ℂ] H)) * ρ.transporter b.d1 pole := by
        simp only [ObservableNet.autInv_def, mul_assoc]
        rw [← mul_assoc (net.repOp g), net.repOp_mul_star, one_mul]
      rw [hfact]
      exact mul_mem (mul_mem (net.autInv_mem_globalVN (ρ.transporter_mem_globalVN _ _))
        (ρ.rep_inner pole g)) (ρ.transporter_mem_globalVN _ _)
    · have hc1 : CausalPoset.perp c b.d1 := CausalPoset.perp_right_mono hc b.d1_le
      have hgc0 : CausalPoset.perp (g • c) (g • b.d0) :=
        CausalSymmetry.smul_perp g (CausalPoset.perp_right_mono hc b.d0_le)
      let a' : net.alg (g • c) := ⟨net.aut g A, net.aut_mem_alg hA⟩
      have hA1 : ρ.map b.d1 c ⟨A, hA⟩ = A := ρ.map_local hc1 ⟨A, hA⟩
      have h1 : ρ.transporter b.d1 pole * A = ρ.map pole c ⟨A, hA⟩ * ρ.transporter b.d1 pole :=
        (congrArg (ρ.transporter b.d1 pole * ·) hA1.symm).trans (ρ.transporter_mul_map _ _ _ _)
      have h2 : (ρ.rep pole g : H →L[ℂ] H) * ρ.map pole c ⟨A, hA⟩ =
          ρ.map pole (g • c) a' * (ρ.rep pole g : H →L[ℂ] H) := by
        rw [← ρ.covariant_map pole c g ⟨A, hA⟩, mul_assoc (_ * _), ρ.star_rep_mul, mul_one]
      have h3 : ρ.transporter pole (g • b.d0) * ρ.map pole (g • c) a' =
          net.aut g A * ρ.transporter pole (g • b.d0) := by
        rw [ρ.transporter_mul_map, ρ.map_local hgc0 a']
      simp only [mul_assoc]; rw [h1, ← mul_assoc (ρ.rep pole g : H →L[ℂ] H), h2]
      simp only [mul_assoc]; rw [← mul_assoc (ρ.transporter pole (g • b.d0)), h3]
      simp only [mul_assoc]
      rw [← mul_assoc (star (net.repOp g)) (net.aut g A), net.star_repOp_mul_aut]
      simp only [mul_assoc]
  star_op_mul_op g b := by
    let u : unitary (H →L[ℂ] H) :=
      star (net.rep g) * ⟨ρ.transporter pole (g • b.d0), ρ.transporter_mem_unitary _ _⟩ *
        ρ.rep pole g * ⟨ρ.transporter b.d1 pole, ρ.transporter_mem_unitary _ _⟩
    exact Unitary.coe_star_mul_self u
  op_mul_star_op g b := by
    let u : unitary (H →L[ℂ] H) :=
      star (net.rep g) * ⟨ρ.transporter pole (g • b.d0), ρ.transporter_mem_unitary _ _⟩ *
        ρ.rep pole g * ⟨ρ.transporter b.d1 pole, ρ.transporter_mem_unitary _ _⟩
    exact Unitary.coe_mul_star_self u
  cocycle_eq c σ g := by
    symm
    simp only [ObservableNet.autInv_def, Simplex1.smul_d0, Simplex1.smul_d1, c.d1_d0, c.d0_d0,
      c.d1_d1, mul_smul, mul_assoc]
    rw [← mul_assoc (net.repOp g) (star (net.repOp g)), net.repOp_mul_star, one_mul,
      ← mul_assoc (ρ.transporter (g • c.d2.d0) pole), ρ.transporter_comp, ρ.transporter_self,
      one_mul, ← mul_assoc (ρ.rep pole σ : H →L[ℂ] H), ← ρ.rep_mul,
      ← mul_assoc (star (net.repOp g)), ← star_mul, ← net.repOp_mul]

theorem morphismToCocycle_op (pole : K) (ρ : CovariantNetMorphism net) (g : P) (b : Simplex1 K) :
    (morphismToCocycle pole ρ).op g b = star (net.repOp g) * ρ.transporter pole (g • b.d0) *
      (ρ.rep pole g : H →L[ℂ] H) * ρ.transporter b.d1 pole := rfl
@[simp] theorem morphismToCocycle_roberts (pole : K) (ρ : CovariantNetMorphism net)
    (b : Simplex1 K) : (morphismToCocycle pole ρ).roberts b = ρ.transporter b.d1 b.d0 := by
  rw [CovariantCocycle.roberts_def, morphismToCocycle_op, ObservableNet.repOp_one, star_one,
    one_mul, one_smul, ρ.rep_one, mul_one, ρ.transporter_comp]
@[simp] theorem morphismToCocycle_evalPath (pole : K) (ρ : CovariantNetMorphism net)
    {a o : K} (p : CausalPath K a o) :
    (morphismToCocycle pole ρ).evalPath p = ρ.transporter a o := by
  induction p with
  | single b => exact morphismToCocycle_roberts pole ρ b
  | step b _ ih =>
      rw [CovariantCocycle.evalPath_step, morphismToCocycle_roberts, ih, ρ.transporter_comp]
@[simp] theorem morphismToCocycle_transporter (pole : K) (ρ : CovariantNetMorphism net)
    (a o : K) : (morphismToCocycle pole ρ).transporter a o = ρ.transporter a o := by
  rw [← (morphismToCocycle pole ρ).evalPath_eq_transporter (CausalPoset.k6_total a o).some,
    morphismToCocycle_evalPath]
@[simp] theorem morphismToCocycle_covRep (pole : K) (ρ : CovariantNetMorphism net)
    (o : K) (g : P) : (morphismToCocycle pole ρ).covRep o g = (ρ.rep o g : H →L[ℂ] H) := by
  rw [CovariantCocycle.covRep_def, morphismToCocycle_transporter, CovariantCocycle.vertexOp_def,
    morphismToCocycle_op, Simplex1.degen_d0, Simplex1.degen_d1]
  simp only [mul_assoc]
  rw [← mul_assoc (net.repOp g), net.repOp_mul_star, one_mul,
    ← mul_assoc (ρ.transporter (g • o) o), ρ.transporter_comp,
    ← mul_assoc (ρ.transporter pole o), ρ.transporter_mul_rep pole o g, mul_assoc,
    ρ.transporter_comp, ρ.transporter_self, mul_one]

/-- Backward functor on intertwiners with pole `pole : K`: sends `t ∈ (ρ, γ)` to the cocycle
intertwiner `(t_o)` computed via `v^γ(pole → o) t_{pole} v^ρ(o → pole) = t_o`. -/
def morphismToCocycleHom (pole : K) {ρ γ : CovariantNetMorphism net}
    (t : MorphismIntertwiner ρ γ) :
    Intertwiner (morphismToCocycle pole ρ) (morphismToCocycle pole γ) where
  app o := γ.transporter pole o * t.app pole * ρ.transporter o pole
  mem_alg o := by
    rw [← t.intertwine_transporter pole o, mul_assoc, ρ.transporter_comp, ρ.transporter_self,
      mul_one]; exact t.mem_alg o
  intertwine g b := by
    have happ : ∀ a : K, γ.transporter pole a * t.app pole * ρ.transporter a pole = t.app a :=
      fun a => by
        rw [← t.intertwine_transporter pole a, mul_assoc, ρ.transporter_comp, ρ.transporter_self,
          mul_one]
    rw [happ (g • b.d0), happ b.d1]
    simp only [morphismToCocycle_op, mul_assoc]
    rw [← mul_assoc (net.autInv g _), net.autInv_mul_star_repOp, mul_assoc (star (net.repOp g)),
      ← mul_assoc (t.app _), t.intertwine_transporter pole (g • b.d0),
      mul_assoc (γ.transporter _ _), ← mul_assoc (t.app pole), t.intertwine_rep pole g,
      mul_assoc (γ.rep pole g : H →L[ℂ] H), t.intertwine_transporter b.d1 pole]
@[simp] theorem morphismToCocycleHom_app (pole : K) {ρ γ : CovariantNetMorphism net}
    (t : MorphismIntertwiner ρ γ) (o : K) : (morphismToCocycleHom pole t).app o = t.app o := by
  change γ.transporter pole o * t.app pole * ρ.transporter o pole = t.app o
  rw [← t.intertwine_transporter pole o, mul_assoc, ρ.transporter_comp, ρ.transporter_self,
    mul_one]

/-- Covariant functor `\Delta_c(\mathcal{A}_K) ⥤ Z^1_c(\mathcal{A}_K)` at pole `pole`. -/
noncomputable def morphismToCocycleFunctor (pole : K) :
    CovariantNetMorphism net ⥤ CovariantCocycle net where
  obj := morphismToCocycle pole; map := morphismToCocycleHom pole
  map_id _ := Intertwiner.ext (funext fun _ => by simp)
  map_comp _ _ := Intertwiner.ext (funext fun _ => by simp)

/-- Unital $C^*$-functor `\Delta_c(\mathcal{A}_K) → Z^1_c(\mathcal{A}_K)` at pole `pole`. -/
noncomputable def morphismToCocycleCStarFunctor (pole : K) :
    CStarFunctor (covariantNetMorphismCStarCategory net)
      (covariantCocycleCStarCategory net) where
  obj := morphismToCocycle pole; map := morphismToCocycleHom pole
  map_add {ρ γ} f g := Intertwiner.ext (funext fun o => by
    let ρ' : CovariantNetMorphism net := ρ; let γ' : CovariantNetMorphism net := γ
    let f' : MorphismIntertwiner ρ' γ' := f; let g' : MorphismIntertwiner ρ' γ' := g
    change (morphismToCocycleHom pole (f' + g')).app o =
      (morphismToCocycleHom pole f' + morphismToCocycleHom pole g').app o; simp)
  map_smul {ρ γ} c f := Intertwiner.ext (funext fun o => by
    let ρ' : CovariantNetMorphism net := ρ; let γ' : CovariantNetMorphism net := γ
    let f' : MorphismIntertwiner ρ' γ' := f
    change (morphismToCocycleHom pole (c • f')).app o =
      (c • morphismToCocycleHom pole f').app o; simp)
  map_comp {ρ γ δ} f g := Intertwiner.ext (funext fun o => by
    let ρ' : CovariantNetMorphism net := ρ; let γ' : CovariantNetMorphism net := γ
    let δ' : CovariantNetMorphism net := δ; let f' : MorphismIntertwiner γ' δ' := f
    let g' : MorphismIntertwiner ρ' γ' := g
    change (morphismToCocycleHom pole (f'.comp g')).app o =
      ((morphismToCocycleHom pole f').comp (morphismToCocycleHom pole g')).app o; simp)
  map_starHom {ρ γ} f := Intertwiner.ext (funext fun o => by
    let ρ' : CovariantNetMorphism net := ρ; let γ' : CovariantNetMorphism net := γ
    let f' : MorphismIntertwiner ρ' γ' := f
    change (morphismToCocycleHom pole f'.star).app o = (morphismToCocycleHom pole f').star.app o
    simp)

theorem isUnital_morphismToCocycleCStarFunctor (pole : K) :
    (morphismToCocycleCStarFunctor (net := net) pole).IsUnitalFunctor := fun ρ =>
  Intertwiner.ext (funext fun o => by
    let ρ' : CovariantNetMorphism net := ρ
    change (morphismToCocycleHom pole (MorphismIntertwiner.id ρ')).app o =
      (Intertwiner.id (morphismToCocycle pole ρ')).app o; simp)

/-- Strict left roundtrip: `morphismToCocycle pole (cocycleToMorphism X) = X`. -/
theorem morphismToCocycle_cocycleToMorphism (pole : K) (X : CovariantCocycle net) :
    morphismToCocycle pole (cocycleToMorphism X) = X := by
  refine CovariantCocycle.ext (funext fun g => funext fun b => ?_)
  simp only [morphismToCocycle_op, cocycleToMorphism_transporter, cocycleToMorphism_rep,
    CovariantCocycle.covRep_def]
  have h1 : X.op g b = X.vertexOp b.d0 g * X.roberts b := by
    simpa [mul_one, one_smul, ObservableNet.autInv_one, CovariantCocycle.vertexOp_def,
      CovariantCocycle.roberts_def] using X.cocycle_eq (Simplex2.mkDegenLeft b) g 1
  simp only [mul_assoc]
  rw [← mul_assoc (X.transporter pole (g • b.d0)), X.transporter_comp,
    ← mul_assoc (X.transporter (g • pole) (g • b.d0)),
    ← mul_assoc (X.transporter (g • pole) (g • b.d0) * _),
    X.transporter_smul_mul_rep_mul_vertexOp g pole b.d0]
  simp only [mul_assoc]
  rw [← mul_assoc (star (net.repOp g)), net.star_repOp_mul_self, one_mul,
    X.transporter_comp, X.transporter_single, ← h1]

/-- Strict right roundtrip: `cocycleToMorphism (morphismToCocycle pole ρ) = ρ`. -/
theorem cocycleToMorphism_morphismToCocycle (pole : K) (ρ : CovariantNetMorphism net) :
    cocycleToMorphism (morphismToCocycle pole ρ) = ρ := by
  refine CovariantNetMorphism.ext
    (funext fun o => funext fun a => StarAlgHom.ext fun x => ?_)
    (funext fun a => funext fun o => ?_)
    (funext fun o => MonoidHom.ext fun g => Subtype.ext ?_)
  · change (morphismToCocycle pole ρ).rhoAt o a (x : H →L[ℂ] H) = ρ.map o a x
    rw [CovariantCocycle.rhoAt_def, morphismToCocycle_transporter,
      ← ρ.map_local (perpWitness_perp a) x, ρ.conj_transporter_map]
  · simp
  · change (morphismToCocycle pole ρ).covRep o g = (ρ.rep o g : H →L[ℂ] H); simp

/-- Canonical unit intertwiner `X → morphismToCocycle pole (cocycleToMorphism X)`. -/
def cocycleUnitHom (pole : K) (X : CovariantCocycle net) :
    Intertwiner X (morphismToCocycle pole (cocycleToMorphism X)) :=
  ⟨fun _ => 1, fun _ => one_mem _, fun _ _ => by
    rw [ObservableNet.autInv_one_op, one_mul, mul_one, morphismToCocycle_cocycleToMorphism pole X]⟩
@[simp] theorem cocycleUnitHom_app (pole : K) (X : CovariantCocycle net) (o : K) :
    (cocycleUnitHom pole X).app o = 1 := rfl

/-- Canonical inverse unit intertwiner `morphismToCocycle pole (cocycleToMorphism X) → X`. -/
def cocycleUnitInv (pole : K) (X : CovariantCocycle net) :
    Intertwiner (morphismToCocycle pole (cocycleToMorphism X)) X :=
  ⟨fun _ => 1, fun _ => one_mem _, fun _ _ => by
    rw [ObservableNet.autInv_one_op, one_mul, mul_one, morphismToCocycle_cocycleToMorphism pole X]⟩
@[simp] theorem cocycleUnitInv_app (pole : K) (X : CovariantCocycle net) (o : K) :
    (cocycleUnitInv pole X).app o = 1 := rfl

/-- Canonical counit intertwiner `cocycleToMorphism (morphismToCocycle pole ρ) → ρ`. -/
def morphismCounitHom (pole : K) (ρ : CovariantNetMorphism net) :
    MorphismIntertwiner (cocycleToMorphism (morphismToCocycle pole ρ)) ρ :=
  ⟨fun _ => 1, fun _ => one_mem _,
    fun _ _ _ => by rw [one_mul, mul_one, cocycleToMorphism_morphismToCocycle pole ρ],
    fun _ _ => by rw [one_mul, mul_one, cocycleToMorphism_morphismToCocycle pole ρ],
    fun _ _ => by rw [one_mul, mul_one, cocycleToMorphism_morphismToCocycle pole ρ]⟩
@[simp] theorem morphismCounitHom_app (pole : K) (ρ : CovariantNetMorphism net) (o : K) :
    (morphismCounitHom pole ρ).app o = 1 := rfl

/-- Canonical inverse counit intertwiner `ρ → cocycleToMorphism (morphismToCocycle pole ρ)`. -/
def morphismCounitInv (pole : K) (ρ : CovariantNetMorphism net) :
    MorphismIntertwiner ρ (cocycleToMorphism (morphismToCocycle pole ρ)) :=
  ⟨fun _ => 1, fun _ => one_mem _,
    fun _ _ _ => by rw [one_mul, mul_one, cocycleToMorphism_morphismToCocycle pole ρ],
    fun _ _ => by rw [one_mul, mul_one, cocycleToMorphism_morphismToCocycle pole ρ],
    fun _ _ => by rw [one_mul, mul_one, cocycleToMorphism_morphismToCocycle pole ρ]⟩
@[simp] theorem morphismCounitInv_app (pole : K) (ρ : CovariantNetMorphism net) (o : K) :
    (morphismCounitInv pole ρ).app o = 1 := rfl

/-- Equivalence of categories `Z^1_c(\mathcal{A}_K) ≌ \Delta_c(\mathcal{A}_K)` (**Proposition**,
§3.3). -/
noncomputable def cocycleCategoryEquivalence (pole : K) :
    CovariantCocycle net ≌ CovariantNetMorphism net where
  functor := cocycleToMorphismFunctor; inverse := morphismToCocycleFunctor pole
  unitIso := NatIso.ofComponents
    (fun X => { hom := cocycleUnitHom pole X, inv := cocycleUnitInv pole X
                hom_inv_id := Intertwiner.ext (funext fun _ => one_mul 1)
                inv_hom_id := Intertwiner.ext (funext fun _ => one_mul 1) })
    (fun f => Intertwiner.ext (funext fun o => by
      change (cocycleUnitHom pole _).app o * f.app o =
        (morphismToCocycleHom pole (cocycleToMorphismHom f)).app o * (cocycleUnitHom pole _).app o
      simp))
  counitIso := NatIso.ofComponents
    (fun ρ => { hom := morphismCounitHom pole ρ, inv := morphismCounitInv pole ρ
                hom_inv_id := MorphismIntertwiner.ext (funext fun _ => one_mul 1)
                inv_hom_id := MorphismIntertwiner.ext (funext fun _ => one_mul 1) })
    (fun f => MorphismIntertwiner.ext (funext fun o => by
      change (morphismCounitHom pole _).app o *
          (cocycleToMorphismHom (morphismToCocycleHom pole f)).app o =
        f.app o * (morphismCounitHom pole _).app o; simp))
  functor_unitIso_comp X := MorphismIntertwiner.ext (funext fun o => by
    change (morphismCounitHom pole _).app o * (cocycleToMorphismHom (cocycleUnitHom pole X)).app o =
      1; simp)

/-- Unitary $C^*$-category equivalence between `covariantCocycleCStarCategory net` and
`covariantNetMorphismCStarCategory net` (**Proposition**, §3.3). -/
noncomputable def cocycleCStarEquivalence (pole : K) :
    (covariantCocycleCStarCategory net).UnitaryEquivalence
      (covariantNetMorphismCStarCategory net) where
  functor := cocycleToMorphismCStarFunctor; inverse := morphismToCocycleCStarFunctor pole
  isUnital_functor := isUnital_cocycleToMorphismCStarFunctor
  isUnital_inverse := isUnital_morphismToCocycleCStarFunctor pole
  unitIso X := let X' : CovariantCocycle net := X
    { hom := cocycleUnitHom pole X'
      starHom_comp_hom := Intertwiner.ext (funext fun o => by
        change (cocycleUnitHom pole X').star.app o * (cocycleUnitHom pole X').app o = 1; simp)
      hom_comp_starHom := Intertwiner.ext (funext fun o => by
        change (cocycleUnitHom pole X').app o * (cocycleUnitHom pole X').star.app o = 1; simp) }
  unitIso_naturality {X Y} f := Intertwiner.ext (funext fun o => by
    let X' : CovariantCocycle net := X; let Y' : CovariantCocycle net := Y
    let f' : Intertwiner X' Y' := f
    change (cocycleUnitHom pole Y').app o * f'.app o =
      (morphismToCocycleHom pole (cocycleToMorphismHom f')).app o * (cocycleUnitHom pole X').app o
    simp)
  counitIso ρ := let ρ' : CovariantNetMorphism net := ρ
    { hom := morphismCounitHom pole ρ'
      starHom_comp_hom := MorphismIntertwiner.ext (funext fun o => by
        change (morphismCounitHom pole ρ').star.app o * (morphismCounitHom pole ρ').app o = 1
        simp)
      hom_comp_starHom := MorphismIntertwiner.ext (funext fun o => by
        change (morphismCounitHom pole ρ').app o * (morphismCounitHom pole ρ').star.app o = 1
        simp) }
  counitIso_naturality {ρ γ} f := MorphismIntertwiner.ext (funext fun o => by
    let ρ' : CovariantNetMorphism net := ρ; let γ' : CovariantNetMorphism net := γ
    let f' : MorphismIntertwiner ρ' γ' := f
    change (morphismCounitHom pole γ').app o *
        (cocycleToMorphismHom (morphismToCocycleHom pole f')).app o =
      f'.app o * (morphismCounitHom pole ρ').app o; simp)

/-- A covariant 1-cocycle `X` is irreducible if and only if its associated net morphism
`cocycleToMorphism X` is irreducible. -/
theorem isIrreducible_cocycleToMorphism_iff (X : CovariantCocycle net) :
    (cocycleToMorphism X).IsIrreducible ↔ X.IsIrreducible := by
  refine ⟨fun hX t => ?_, fun hX t => ?_⟩
  · obtain ⟨c, hc⟩ := hX (cocycleToMorphismHom t)
    refine ⟨c, Intertwiner.ext (funext fun o => ?_)⟩
    simpa using congrArg (fun u : MorphismIntertwiner _ _ => u.app o) hc
  · let pole : K := CausalPoset.nonempty.some
    have hs := morphismToCocycle_cocycleToMorphism pole X
    let t' : Intertwiner X X := ⟨t.app, t.mem_alg, fun g b => by
      simpa only [morphismToCocycleHom_app, hs] using (morphismToCocycleHom pole t).intertwine g b⟩
    obtain ⟨c, hc⟩ := hX t'
    refine ⟨c, MorphismIntertwiner.ext (funext fun o => ?_)⟩
    simpa [t'] using congrArg (fun u : Intertwiner X X => u.app o) hc

end Equivalence

end Papers.arxiv_2306_08449
