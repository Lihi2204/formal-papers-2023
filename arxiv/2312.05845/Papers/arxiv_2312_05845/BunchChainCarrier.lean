module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Jenei, "Densification in classes of
   involutive commutative residuated lattices", arXiv:2312.05845,
   https://arxiv.org/abs/2312.05845. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2312.05845/README.md.
-/

public import Papers.arxiv_2312_05845.FLeAndBunch

import Mathlib.Algebra.Order.Group.Defs

/-!
# Layered Chain Carrier and Order Equivalence `(I)` for Bunches of Layer Groups

This module constructs the layered chain carrier `ChainCarrier ℬ` ($\bigsqcup_{u \in \kappa} L_u$)
associated to a bunch of layer groups `ℬ : BunchOfLayerGroups`, defines the transition
extensions `zeta` and `rho` / `rhoLayer`, endows `ChainCarrier ℬ` with its linear order
`instLinearOrderChainCarrier`, and proves equivalence `(I)` with the direct-system order
`layerOrderLt` (Section 3, Theorem 3.1(B), lines 707–779 and 892–1120).

## Main declarations

- `LayerElem`, `ChainCarrier`, `LayerElem.IsGrp`, `LayerElem.IsDot`, `LayerElem.gamma`:
  elements of layers $L_u = G_u \sqcup \accentset{\bullet}H_u$ and the projection $\gamma_u$.
- `zeta`, `rho`, `rhoLayer`: transition extensions $\zeta_{u \to v}$ and equal-layer projections
  $\rho_w$.
- `chainLt`, `instLinearOrderChainCarrier`, `ChainCarrier.lt_same_layer_iff`,
  `ChainCarrier.le_same_layer_iff`: strict and non-strict linear order on `ChainCarrier ℬ`.
- `layerOrderLt`, `layerOrderLe`, `sameLayerLt`, `jenReprLt`, `chainLt_iff_jenReprLt`: single-layer
  extended order $<_u$, direct-system order `jenReprLt`, and equivalence `(I)`.

## Source correspondence

- `IULfp_SSC.tex` (Section 3, lines 707–779 and 892–1120):
  - `LayerElem`, `ChainCarrier`, `zeta` (`EZazX`–`DEFzeta`, lines 707–754).
  - `chainLt` (`INNENfrom`–`kisebbD`, lines 756–779).
  - Equivalence proof `(I)` (`RendeZesINNOVATIVAN`, lines 892–1120).
-/

@[expose] public section

namespace Papers.arxiv_2312_05845

universe u v

section Carrier

/-- Elements of the $u$-th layer $L_u$: either a group element $x \in G_u$ or (when
$u \in \kappa_I$) a dotted copy $\accentset{\bullet}{a} \in \accentset{\bullet}{H}_u$ of
$a \in H_u$. -/
inductive LayerElem (ℬ : BunchOfLayerGroups.{u, v}) (u : ℬ.κ) : Type v where
  /-- An undotted group element $x \in G_u$. -/
  | grp : ℬ.G u → LayerElem ℬ u
  /-- A dotted subgroup element $\accentset{\bullet}{a} \in \accentset{\bullet}{H}_u$. -/
  | dot : (hu : ℬ.part u = .I) → ℬ.H u hu → LayerElem ℬ u

namespace LayerElem

variable {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ}

/-- Predicate holding when a layer element lies in $G_w$. -/
def IsGrp : LayerElem ℬ w → Prop
  | .grp _ => True
  | .dot _ _ => False

/-- Predicate holding when a layer element lies in $\accentset{\bullet}{H}_w$. -/
def IsDot : LayerElem ℬ w → Prop
  | .grp _ => False
  | .dot _ _ => True

/-- The group-projection map $\gamma_w : L_w \to G_w$ sending $x \in G_w$ to $x$ and
$\accentset{\bullet}{a} \in \accentset{\bullet}{H}_w$ to $a$. -/
def gamma : LayerElem ℬ w → ℬ.G w
  | .grp x => x
  | .dot _ a => a.1

@[simp] theorem isGrp_grp (x : ℬ.G w) : (LayerElem.grp x : LayerElem ℬ w).IsGrp := trivial
@[simp] theorem not_isGrp_dot (hu : ℬ.part w = .I) (a : ℬ.H w hu) :
    ¬ (LayerElem.dot hu a : LayerElem ℬ w).IsGrp := id
@[simp] theorem not_isDot_grp (x : ℬ.G w) :
    ¬ (LayerElem.grp x : LayerElem ℬ w).IsDot := id
@[simp] theorem isDot_dot (hu : ℬ.part w = .I) (a : ℬ.H w hu) :
    (LayerElem.dot hu a : LayerElem ℬ w).IsDot := trivial
@[simp] theorem gamma_grp (x : ℬ.G w) : (LayerElem.grp x : LayerElem ℬ w).gamma = x := rfl
@[simp] theorem gamma_dot (hu : ℬ.part w = .I) (a : ℬ.H w hu) :
    (LayerElem.dot hu a : LayerElem ℬ w).gamma = a.1 := rfl

@[simp] theorem not_isGrp_iff_isDot {e : LayerElem ℬ w} : ¬ e.IsGrp ↔ e.IsDot := by
  cases e <;> simp

@[simp] theorem not_isDot_iff_isGrp {e : LayerElem ℬ w} : ¬ e.IsDot ↔ e.IsGrp := by
  cases e <;> simp

theorem part_eq_I_of_isDot {e : LayerElem ℬ w} (he : e.IsDot) : ℬ.part w = .I := by
  cases e with | grp _ => simp at he | dot hu _ => exact hu

theorem isGrp_of_part_ne_I {e : LayerElem ℬ w} (hw : ℬ.part w ≠ .I) : e.IsGrp := by
  cases e with | grp _ => trivial | dot hu _ => exact False.elim (hw hu)

theorem gamma_mem_H_of_isDot {e : LayerElem ℬ w} (hw : ℬ.part w = .I) (he : e.IsDot) :
    e.gamma ∈ ℬ.H w hw := by
  cases e with | grp _ => simp at he | dot _ a => exact a.2

/-- Extensionality on `LayerElem ℬ w` via `gamma` and `IsDot`. -/
theorem ext_iff {e₁ e₂ : LayerElem ℬ w} :
    e₁ = e₂ ↔ e₁.gamma = e₂.gamma ∧ (e₁.IsDot ↔ e₂.IsDot) := by
  constructor
  · rintro rfl; exact ⟨rfl, Iff.rfl⟩
  · rintro ⟨hγ, hdot⟩
    cases e₁ with
    | grp g₁ => cases e₂ with
      | grp g₂ => exact congrArg grp hγ
      | dot _ _ => simp at hdot
    | dot hu₁ a₁ => cases e₂ with
      | grp _ => simp at hdot
      | dot hu₂ a₂ => exact congrArg (dot hu₁) (Subtype.ext hγ)

theorem eq_of_gamma_eq_of_isGrp {e₁ e₂ : LayerElem ℬ w} (hγ : e₁.gamma = e₂.gamma)
    (h₁ : e₁.IsGrp) (h₂ : e₂.IsGrp) : e₁ = e₂ :=
  ext_iff.mpr ⟨hγ, by simp [not_isDot_iff_isGrp.mpr h₁, not_isDot_iff_isGrp.mpr h₂]⟩

theorem eq_of_gamma_eq_of_isDot {e₁ e₂ : LayerElem ℬ w} (hγ : e₁.gamma = e₂.gamma)
    (h₁ : e₁.IsDot) (h₂ : e₂.IsDot) : e₁ = e₂ :=
  ext_iff.mpr ⟨hγ, by simp [h₁, h₂]⟩

end LayerElem

/-- The underlying set $X = \bigsqcup_{u \in \kappa} L_u$ of the involutive $\mathrm{FL}_e$-chain
associated to a bunch of layer groups. -/
abbrev ChainCarrier (ℬ : BunchOfLayerGroups.{u, v}) : Type (max u v) :=
  Σ w : ℬ.κ, LayerElem ℬ w

/-- The extended transition map $\zeta_{u \to v} = \varsigma_{u \to v} \circ \gamma_u : L_u \to G_v$
for $u \le v$ in the skeleton. -/
def zeta {ℬ : BunchOfLayerGroups.{u, v}} {u₁ u₂ : ℬ.κ} (h : u₁ ≤ u₂)
    (x : LayerElem ℬ u₁) : ℬ.G u₂ :=
  ℬ.tr h x.gamma

/-- Definitional unfolding of `zeta`. -/
theorem zeta_def {ℬ : BunchOfLayerGroups.{u, v}} {u₁ u₂ : ℬ.κ} (h : u₁ ≤ u₂)
    (x : LayerElem ℬ u₁) : zeta h x = ℬ.tr h x.gamma := rfl

@[simp] theorem zeta_grp {ℬ : BunchOfLayerGroups.{u, v}} {u₁ u₂ : ℬ.κ} (h : u₁ ≤ u₂)
    (g : ℬ.G u₁) : zeta h (.grp g) = ℬ.tr h g := rfl

@[simp] theorem zeta_dot {ℬ : BunchOfLayerGroups.{u, v}} {u₁ u₂ : ℬ.κ} (h : u₁ ≤ u₂)
    (hu : ℬ.part u₁ = .I) (a : ℬ.H u₁ hu) : zeta h (.dot hu a) = ℬ.tr h a.1 := rfl

@[simp] theorem zeta_self {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ} (x : LayerElem ℬ w) :
    zeta (le_refl w) x = x.gamma :=
  ℬ.tr_self_apply x.gamma

theorem zeta_eq_gamma {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ} (h : w ≤ w)
    (x : LayerElem ℬ w) : zeta h x = x.gamma :=
  zeta_self x

theorem tr_zeta {ℬ : BunchOfLayerGroups.{u, v}} {u₁ u₂ u₃ : ℬ.κ}
    (h₁₂ : u₁ ≤ u₂) (h₂₃ : u₂ ≤ u₃) (x : LayerElem ℬ u₁) :
    ℬ.tr h₂₃ (zeta h₁₂ x) = zeta (h₁₂.trans h₂₃) x :=
  (ℬ.tr_comp_apply h₁₂ h₂₃ x.gamma).symm

theorem zeta_mem_H_of_lt {ℬ : BunchOfLayerGroups.{u, v}} {u₁ u₂ : ℬ.κ}
    (hlt : u₁ < u₂) (hu₂ : ℬ.part u₂ = .I) (x : LayerElem ℬ u₁) :
    zeta hlt.le x ∈ ℬ.H u₂ hu₂ :=
  ℬ.tr_mem_H hlt hu₂ x.gamma

theorem zeta_mem_H_of_le_of_isDot {ℬ : BunchOfLayerGroups.{u, v}} {u₁ u₂ : ℬ.κ}
    (hle : u₁ ≤ u₂) (hu₂ : ℬ.part u₂ = .I) {x : LayerElem ℬ u₁} (hx : x.IsDot) :
    zeta hle x ∈ ℬ.H u₂ hu₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simpa only [zeta_self] using x.gamma_mem_H_of_isDot hu₂ hx
  · exact zeta_mem_H_of_lt hlt hu₂ x

theorem zeta_lt_of_zeta_lt {ℬ : BunchOfLayerGroups.{u, v}} {u₁ u₂ w₁ w₂ : ℬ.κ}
    (h₁ : u₁ ≤ w₁) (h₂ : u₂ ≤ w₁) (hw : w₁ ≤ w₂)
    {x : LayerElem ℬ u₁} {y : LayerElem ℬ u₂}
    (hlt : zeta (h₁.trans hw) x < zeta (h₂.trans hw) y) : zeta h₁ x < zeta h₂ y := by
  by_contra hnot
  have hle' := OrderHomClass.mono (ℬ.tr hw) (le_of_not_gt hnot)
  rw [tr_zeta h₂ hw y, tr_zeta h₁ hw x] at hle'
  exact not_lt_of_ge hle' hlt

/-- Equal index-projection `rho`: shifts an element $x \in L_u$ up to layer $v$ when $u < v$,
leaving $x$ fixed when $v \le u$. -/
noncomputable def rho {ℬ : BunchOfLayerGroups.{u, v}} (w : ℬ.κ)
    (x : ChainCarrier ℬ) : ChainCarrier ℬ := by
  classical
  exact if h : w ≤ x.1 then x else ⟨w, .grp (zeta (le_of_not_ge h) x.2)⟩

theorem rho_of_le {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ} {x : ChainCarrier ℬ}
    (h : w ≤ x.1) : rho w x = x := by
  classical simp only [rho, h, ↓reduceDIte]

@[simp] theorem rho_mk_self {ℬ : BunchOfLayerGroups.{u, v}} (w : ℬ.κ) (e : LayerElem ℬ w) :
    rho w ⟨w, e⟩ = ⟨w, e⟩ :=
  rho_of_le (le_refl w)

theorem rho_of_lt {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ} {x : ChainCarrier ℬ}
    (h : x.1 < w) : rho w x = ⟨w, .grp (zeta h.le x.2)⟩ := by
  classical simp only [rho, not_le_of_gt h, ↓reduceDIte]

theorem rho_mk_of_lt {ℬ : BunchOfLayerGroups.{u, v}} {u₁ w : ℬ.κ} (h : u₁ < w)
    (e : LayerElem ℬ u₁) : rho w ⟨u₁, e⟩ = ⟨w, .grp (zeta h.le e)⟩ :=
  rho_of_lt h

theorem rho_fst_of_le {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ} {x : ChainCarrier ℬ}
    (h : x.1 ≤ w) : (rho w x).1 = w := by
  rcases eq_or_lt_of_le h with h1 | h1
  · rw [rho_of_le h1.ge, h1]
  · rw [rho_of_lt h1]

/-- Layer-valued projection $\rho_w(x) \in L_w$ when $x.1 \le w$. -/
noncomputable def rhoLayer {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ}
    (x : ChainCarrier ℬ) (hxw : x.1 ≤ w) : LayerElem ℬ w := by
  classical
  exact if h : x.1 = w then h ▸ x.2 else .grp (zeta hxw x.2)

theorem rho_eq_mk_rhoLayer {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ}
    (x : ChainCarrier ℬ) (hxw : x.1 ≤ w) : rho w x = ⟨w, rhoLayer x hxw⟩ := by
  classical
  rcases eq_or_lt_of_le hxw with h | h
  · rw [rho_of_le h.ge]; simp only [rhoLayer, h, ↓reduceDIte]
    cases x with | mk x₁ x₂ => dsimp at h; subst h; rfl
  · rw [rho_of_lt h]; simp only [rhoLayer, h.ne, ↓reduceDIte]

@[simp] theorem rhoLayer_self {ℬ : BunchOfLayerGroups.{u, v}} (w : ℬ.κ) (e : LayerElem ℬ w) :
    rhoLayer (⟨w, e⟩ : ChainCarrier ℬ) (le_refl w) = e := by
  classical simp only [rhoLayer, ↓reduceDIte]

theorem rhoLayer_of_lt {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ} {x : ChainCarrier ℬ}
    (h : x.1 < w) : rhoLayer x h.le = .grp (zeta h.le x.2) := by
  classical simp only [rhoLayer, h.ne, ↓reduceDIte]

@[simp] theorem gamma_rhoLayer {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ}
    (x : ChainCarrier ℬ) (hxw : x.1 ≤ w) : (rhoLayer x hxw).gamma = zeta hxw x.2 := by
  classical
  rcases eq_or_lt_of_le hxw with h | h
  · simp only [rhoLayer, h, ↓reduceDIte]
    cases x with | mk x₁ x₂ => dsimp at h; subst h; exact (zeta_self x₂).symm
  · simp only [rhoLayer_of_lt h, LayerElem.gamma_grp]

@[simp] theorem isDot_rhoLayer_iff {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ}
    (x : ChainCarrier ℬ) (hxw : x.1 ≤ w) :
    (rhoLayer x hxw).IsDot ↔ x.1 = w ∧ x.2.IsDot := by
  classical
  rcases eq_or_lt_of_le hxw with h | h
  · simp only [rhoLayer, h, ↓reduceDIte, true_and]
    cases x with | mk x₁ x₂ => dsimp at h; subst h; rfl
  · simp only [rhoLayer_of_lt h, LayerElem.not_isDot_grp, h.ne, false_and]

@[simp] theorem isGrp_rhoLayer_iff {ℬ : BunchOfLayerGroups.{u, v}} {w : ℬ.κ}
    (x : ChainCarrier ℬ) (hxw : x.1 ≤ w) :
    (rhoLayer x hxw).IsGrp ↔ x.1 < w ∨ x.2.IsGrp := by
  rw [← LayerElem.not_isDot_iff_isGrp, isDot_rhoLayer_iff, not_and,
    LayerElem.not_isDot_iff_isGrp]
  exact ⟨fun h ↦ (eq_or_lt_of_le hxw).elim (fun heq ↦ Or.inr (h heq)) Or.inl,
    fun h heq ↦ h.elim (fun hlt ↦ absurd heq hlt.ne) id⟩

end Carrier

section OrderAndEquivalenceI

variable {ℬ : BunchOfLayerGroups.{u, v}}

/-- Strict chain order on `ChainCarrier ℬ` defined directly from the layer transitions and
tie-breaking rules. -/
def chainLt (x y : ChainCarrier ℬ) : Prop :=
  zeta (le_max_left x.1 y.1) x.2 < zeta (le_max_right x.1 y.1) y.2 ∨
    (zeta (le_max_left x.1 y.1) x.2 = zeta (le_max_right x.1 y.1) y.2 ∧
      ((x.1 < y.1 ∧ y.2.IsGrp) ∨
       (x.1 = y.1 ∧ x.2.IsDot ∧ y.2.IsGrp) ∨
       (y.1 < x.1 ∧ x.2.IsDot)))

/-- Definitional unfolding of `chainLt`. -/
theorem chainLt_def (x y : ChainCarrier ℬ) :
    chainLt x y ↔
      zeta (le_max_left x.1 y.1) x.2 < zeta (le_max_right x.1 y.1) y.2 ∨
        (zeta (le_max_left x.1 y.1) x.2 = zeta (le_max_right x.1 y.1) y.2 ∧
          ((x.1 < y.1 ∧ y.2.IsGrp) ∨
           (x.1 = y.1 ∧ x.2.IsDot ∧ y.2.IsGrp) ∨
           (y.1 < x.1 ∧ x.2.IsDot))) :=
  Iff.rfl

theorem zeta_lt_iff_of_max_eq {a b : ChainCarrier ℬ} {m : ℬ.κ}
    (hm : max a.1 b.1 = m) (ha : a.1 ≤ m) (hb : b.1 ≤ m) :
    zeta (le_max_left a.1 b.1) a.2 < zeta (le_max_right a.1 b.1) b.2 ↔
      zeta ha a.2 < zeta hb b.2 := by
  subst hm; rfl

theorem zeta_eq_iff_of_max_eq {a b : ChainCarrier ℬ} {m : ℬ.κ}
    (hm : max a.1 b.1 = m) (ha : a.1 ≤ m) (hb : b.1 ≤ m) :
    zeta (le_max_left a.1 b.1) a.2 = zeta (le_max_right a.1 b.1) b.2 ↔
      zeta ha a.2 = zeta hb b.2 := by
  subst hm; rfl

private lemma zeta_max_self_lt_iff {w : ℬ.κ} (a b : LayerElem ℬ w) :
    zeta (le_max_left w w) a < zeta (le_max_right w w) b ↔ a.gamma < b.gamma := by
  have h : ∀ {m} (hm : m = w) (ha hb : w ≤ m), (zeta ha a < zeta hb b) ↔ a.gamma < b.gamma := by
    rintro m rfl ha hb; simp only [zeta_self]
  exact h (max_self w) _ _

theorem zeta_max_self_eq_iff {w : ℬ.κ} (a b : LayerElem ℬ w) :
    zeta (le_max_left w w) a = zeta (le_max_right w w) b ↔ a.gamma = b.gamma := by
  have h : ∀ {m} (hm : m = w) (ha hb : w ≤ m), (zeta ha a = zeta hb b) ↔ a.gamma = b.gamma := by
    rintro m rfl ha hb; simp only [zeta_self]
  exact h (max_self w) _ _

theorem chainLt_irrefl (x : ChainCarrier ℬ) : ¬ chainLt x x := by
  rintro (hlt | ⟨_, ⟨hlt, _⟩ | ⟨_, hdot, hgrp⟩ | ⟨hlt, _⟩⟩) <;> first
    | exact lt_irrefl _ hlt | exact (LayerElem.not_isDot_iff_isGrp.mpr hgrp) hdot

theorem chainLt_asymm {x y : ChainCarrier ℬ} (hxy : chainLt x y) : ¬ chainLt y x := by
  intro hyx
  have hyx' : zeta (le_max_right x.1 y.1) y.2 < zeta (le_max_left x.1 y.1) x.2 ∨
      (zeta (le_max_right x.1 y.1) y.2 = zeta (le_max_left x.1 y.1) x.2 ∧
      ((y.1 < x.1 ∧ x.2.IsGrp) ∨ (y.1 = x.1 ∧ y.2.IsDot ∧ x.2.IsGrp) ∨
        (x.1 < y.1 ∧ y.2.IsDot))) := by
    simpa only [chainLt,
      zeta_lt_iff_of_max_eq (max_comm y.1 x.1) (le_max_right x.1 y.1) (le_max_left x.1 y.1),
      zeta_eq_iff_of_max_eq (max_comm y.1 x.1) (le_max_right x.1 y.1) (le_max_left x.1 y.1)]
      using hyx
  rcases hxy with hlt | ⟨heq, htie⟩
  · rcases hyx' with hlt' | ⟨heq', _⟩ <;> [exact lt_asymm hlt hlt'; exact hlt.ne heq'.symm]
  · rcases hyx' with hlt' | ⟨_, htie'⟩
    · exact hlt'.ne heq.symm
    · rcases htie with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;>
        rcases htie' with ⟨h1', h2'⟩ | ⟨h1', h2', h3'⟩ | ⟨h1', h2'⟩ <;> first
      | exact lt_asymm h1 h1' | exact h1.ne h1'.symm | exact h1'.ne h1.symm
      | exact h1.ne h1' | exact h1'.ne h1
      | exact (LayerElem.not_isDot_iff_isGrp.mpr h2) h2'
      | exact (LayerElem.not_isDot_iff_isGrp.mpr h3) h2'
      | exact (LayerElem.not_isDot_iff_isGrp.mpr h2') h2

theorem chainLt_trichotomous (x y : ChainCarrier ℬ) :
    chainLt x y ∨ x = y ∨ chainLt y x := by
  rcases lt_trichotomy (zeta (le_max_left x.1 y.1) x.2)
      (zeta (le_max_right x.1 y.1) y.2) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · have hsym : zeta (le_max_left y.1 x.1) y.2 = zeta (le_max_right y.1 x.1) x.2 :=
      (zeta_eq_iff_of_max_eq (max_comm y.1 x.1)
        (le_max_right x.1 y.1) (le_max_left x.1 y.1)).mpr heq.symm
    rcases lt_trichotomy x.1 y.1 with hu | hu | hu
    · by_cases hy : y.2.IsGrp
      · exact Or.inl (Or.inr ⟨heq, Or.inl ⟨hu, hy⟩⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hsym, Or.inr (Or.inr
          ⟨hu, LayerElem.not_isGrp_iff_isDot.mp hy⟩)⟩))
    · cases x with | mk x₁ x₂ => cases y with | mk y₁ y₂ =>
      dsimp at hu; subst hu; rw [zeta_max_self_eq_iff] at heq
      by_cases hxd : x₂.IsDot <;> by_cases hyd : y₂.IsDot
      · exact Or.inr (Or.inl (congrArg (Sigma.mk x₁)
          (LayerElem.eq_of_gamma_eq_of_isDot heq hxd hyd)))
      · exact Or.inl (Or.inr ⟨(zeta_max_self_eq_iff x₂ y₂).mpr heq, Or.inr (Or.inl
          ⟨rfl, hxd, LayerElem.not_isDot_iff_isGrp.mp hyd⟩)⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨(zeta_max_self_eq_iff y₂ x₂).mpr heq.symm, Or.inr (Or.inl
          ⟨rfl, hyd, LayerElem.not_isDot_iff_isGrp.mp hxd⟩)⟩))
      · exact Or.inr (Or.inl (congrArg (Sigma.mk x₁) (LayerElem.eq_of_gamma_eq_of_isGrp heq
          (LayerElem.not_isDot_iff_isGrp.mp hxd) (LayerElem.not_isDot_iff_isGrp.mp hyd))))
    · by_cases hx : x.2.IsDot
      · exact Or.inl (Or.inr ⟨heq, Or.inr (Or.inr ⟨hu, hx⟩)⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hsym, Or.inl
          ⟨hu, LayerElem.not_isDot_iff_isGrp.mp hx⟩⟩))
  · exact Or.inr (Or.inr (Or.inl ((zeta_lt_iff_of_max_eq (max_comm y.1 x.1)
      (le_max_right x.1 y.1) (le_max_left x.1 y.1)).mpr hgt)))

private lemma zeta_le_of_chainLt {x y : ChainCarrier ℬ} (h : chainLt x y) :
    zeta (le_max_left x.1 y.1) x.2 ≤ zeta (le_max_right x.1 y.1) y.2 := by
  rcases h with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]

theorem chainLt_trans {x y z : ChainCarrier ℬ}
    (hxy : chainLt x y) (hyz : chainLt y z) : chainLt x z := by
  let m := max (max x.1 y.1) z.1
  have hxm : x.1 ≤ m := le_max_of_le_left (le_max_left x.1 y.1)
  have hym : y.1 ≤ m := le_max_of_le_left (le_max_right x.1 y.1)
  have hzm : z.1 ≤ m := le_max_right _ _
  have hxym : zeta hxm x.2 ≤ zeta hym y.2 := by
    simpa only [tr_zeta] using
      OrderHomClass.mono (ℬ.tr (le_max_left (max x.1 y.1) z.1)) (zeta_le_of_chainLt hxy)
  have hyzm : zeta hym y.2 ≤ zeta hzm z.2 := by
    simpa only [tr_zeta] using OrderHomClass.mono (ℬ.tr (max_le hym hzm)) (zeta_le_of_chainLt hyz)
  rcases eq_or_lt_of_le (hxym.trans hyzm) with heq | hlt
  · have hxye : zeta hxm x.2 = zeta hym y.2 := le_antisymm hxym (heq ▸ hyzm)
    have hyze : zeta hym y.2 = zeta hzm z.2 := le_antisymm hyzm (heq.symm ▸ hxym)
    have eq_at : ∀ {a b : ChainCarrier ℬ} (ha : a.1 ≤ m) (hb : b.1 ≤ m),
        max a.1 b.1 = m → zeta ha a.2 = zeta hb b.2 →
        zeta (le_max_left a.1 b.1) a.2 = zeta (le_max_right a.1 b.1) b.2 :=
      fun ha hb hm hab ↦ (zeta_eq_iff_of_max_eq hm ha hb).mpr hab
    have contra_y_eq_m : y.1 = m → False := by
      intro hy_eq_m
      have h1 := eq_at hxm hym (by rw [max_eq_right (hxm.trans_eq hy_eq_m.symm), hy_eq_m]) hxye
      have h2 := eq_at hym hzm (by rw [max_eq_left (hzm.trans_eq hy_eq_m.symm), hy_eq_m]) hyze
      rcases hxy with hlt1 | ⟨_, htie1⟩; · exact hlt1.ne h1
      rcases hyz with hlt2 | ⟨_, htie2⟩; · exact hlt2.ne h2
      have hydot_imp : y.2.IsGrp → False := fun hygrp ↦ by
        rcases htie2 with ⟨hyz1, _⟩ | ⟨_, hydot, _⟩ | ⟨_, hydot⟩ <;> first
          | exact not_lt_of_ge hzm (hy_eq_m ▸ hyz1)
          | exact (LayerElem.not_isDot_iff_isGrp.mpr hygrp) hydot
      rcases htie1 with ⟨_, hygrp⟩ | ⟨_, _, hygrp⟩ | ⟨hyx, _⟩ <;> first
        | exact hydot_imp hygrp | exact not_lt_of_ge hxm (hy_eq_m ▸ hyx)
    have hm_xz : max x.1 z.1 = m := by
      refine le_antisymm (max_le hxm hzm) ?_
      rcases max_choice (max x.1 y.1) z.1 with h1 | h1
      · rcases max_choice x.1 y.1 with h2 | h2
        · exact le_trans (h1.trans h2).le (le_max_left x.1 z.1)
        · exact False.elim (contra_y_eq_m (h2.symm.trans h1.symm))
      · exact le_trans h1.le (le_max_right x.1 z.1)
    refine Or.inr ⟨eq_at hxm hzm hm_xz heq, ?_⟩
    have hy_lt_m : y.1 < m := lt_of_le_of_ne hym contra_y_eq_m
    rcases lt_trichotomy x.1 z.1 with hxz | hxz | hxz
    · have hz_m : z.1 = m := by rw [← hm_xz, max_eq_right hxz.le]
      have h2 := eq_at hym hzm (by rw [max_eq_right (hym.trans_eq hz_m.symm), hz_m]) hyze
      rcases hyz with hlt2 | ⟨_, htie2⟩; · exact absurd h2 hlt2.ne
      rcases htie2 with ⟨_, hzgrp⟩ | ⟨hyz1, _⟩ | ⟨hzy, _⟩ <;> first
        | exact Or.inl ⟨hxz, hzgrp⟩
        | exact absurd hyz1 (hz_m ▸ hy_lt_m).ne
        | exact absurd hzy (not_lt_of_ge (hz_m ▸ hym))
    · have hxm_eq : x.1 = m := by rw [← hm_xz, hxz, max_self]
      have hy_lt_x : y.1 < x.1 := hxm_eq ▸ hy_lt_m
      have hy_lt_z : y.1 < z.1 := hxz ▸ hy_lt_x
      have h1 := eq_at hxm hym (by rw [max_eq_left (hym.trans_eq hxm_eq.symm), hxm_eq]) hxye
      have h2 := eq_at hym hzm
        (by rw [max_eq_right (hym.trans_eq (hxz ▸ hxm_eq).symm), ← hxz, hxm_eq]) hyze
      rcases hxy with hlt1 | ⟨_, htie1⟩; · exact absurd h1 hlt1.ne
      rcases hyz with hlt2 | ⟨_, htie2⟩; · exact absurd h2 hlt2.ne
      refine Or.inr (Or.inl ⟨hxz, ?_, ?_⟩)
      · rcases htie1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hxd⟩
        · exact absurd hy_lt_x (lt_asymm h)
        · exact absurd h.symm hy_lt_x.ne
        · exact hxd
      · rcases htie2 with ⟨_, hzg⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hzg
        · exact absurd h hy_lt_z.ne
        · exact absurd hy_lt_z (lt_asymm h)
    · have hx_m : x.1 = m := by rw [← hm_xz, max_eq_left hxz.le]
      have h1 := eq_at hxm hym (by rw [max_eq_left (hym.trans_eq hx_m.symm), hx_m]) hxye
      rcases hxy with hlt1 | ⟨_, htie1⟩; · exact absurd h1 hlt1.ne
      rcases htie1 with ⟨hxy1, _⟩ | ⟨_, hxdot, _⟩ | ⟨_, hxdot⟩ <;> first
        | exact absurd hxy1 (not_lt_of_ge (hx_m ▸ hym))
        | exact Or.inr (Or.inr ⟨hxz, hxdot⟩)
  · exact Or.inl (zeta_lt_of_zeta_lt
      (le_max_left x.1 z.1) (le_max_right x.1 z.1) (max_le hxm hzm) hlt)

/-- Linear order on `ChainCarrier ℬ`. -/
noncomputable instance instLinearOrderChainCarrier (ℬ : BunchOfLayerGroups.{u, v}) :
    LinearOrder (ChainCarrier ℬ) where
  le x y := chainLt x y ∨ x = y
  lt := chainLt
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hxy hyz := hxy.elim
    (fun h1 ↦ hyz.elim (fun h2 ↦ Or.inl (chainLt_trans h1 h2)) (fun h ↦ h ▸ Or.inl h1))
    (fun h ↦ h ▸ hyz)
  le_antisymm _ _ hxy hyx :=
    hxy.elim (fun h1 ↦ hyx.elim (fun h2 ↦ absurd h2 (chainLt_asymm h1)) Eq.symm) id
  le_total x y := by
    rcases chainLt_trichotomous x y with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  lt_iff_le_not_ge x y :=
    ⟨fun h ↦ ⟨Or.inl h, fun hyx ↦ hyx.elim (chainLt_asymm h)
       (fun heq ↦ chainLt_irrefl _ (heq ▸ h))⟩,
     fun ⟨hxy, hnot⟩ ↦ hxy.elim id (fun h ↦ absurd (Or.inr h.symm) hnot)⟩
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

namespace ChainCarrier

@[simp] theorem lt_iff_chainLt {x y : ChainCarrier ℬ} : x < y ↔ chainLt x y := Iff.rfl

theorem le_iff_chainLt_or_eq {x y : ChainCarrier ℬ} : x ≤ y ↔ chainLt x y ∨ x = y := Iff.rfl

theorem zeta_le_of_le {x y : ChainCarrier ℬ} (h : x ≤ y) {w : ℬ.κ}
    (hx : x.1 ≤ w) (hy : y.1 ≤ w) : zeta hx x.2 ≤ zeta hy y.2 := by
  have h1 : zeta (le_max_left x.1 y.1) x.2 ≤ zeta (le_max_right x.1 y.1) y.2 := by
    rcases h with hlt | rfl <;> [exact zeta_le_of_chainLt hlt; exact le_rfl]
  simpa only [tr_zeta] using OrderHomClass.mono (ℬ.tr (max_le hx hy)) h1

theorem lt_same_layer_iff {w : ℬ.κ} {a b : LayerElem ℬ w} :
    (⟨w, a⟩ : ChainCarrier ℬ) < ⟨w, b⟩ ↔
      a.gamma < b.gamma ∨ (a.gamma = b.gamma ∧ a.IsDot ∧ b.IsGrp) := by
  simp only [lt_iff_chainLt, chainLt, zeta_max_self_lt_iff, zeta_max_self_eq_iff,
    lt_irrefl, false_and, true_and, false_or, or_false]

theorem le_same_layer_iff {w : ℬ.κ} {a b : LayerElem ℬ w} :
    (⟨w, a⟩ : ChainCarrier ℬ) ≤ ⟨w, b⟩ ↔
      a.gamma < b.gamma ∨ (a.gamma = b.gamma ∧ (a.IsDot ∨ b.IsGrp)) := by
  rw [le_iff_lt_or_eq, lt_same_layer_iff]
  constructor
  · rintro ((hlt | ⟨heq, hd, _⟩) | heq)
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, Or.inl hd⟩
    · have hab : a = b := eq_of_heq (Sigma.mk.inj heq).2
      subst hab; refine Or.inr ⟨rfl, ?_⟩; cases a <;> simp
  · rintro (hlt | ⟨heq, hd | hg⟩)
    · exact Or.inl (Or.inl hlt)
    · by_cases hb : b.IsGrp
      · exact Or.inl (Or.inr ⟨heq, hd, hb⟩)
      · exact Or.inr (congrArg (Sigma.mk w)
          (LayerElem.eq_of_gamma_eq_of_isDot heq hd (LayerElem.not_isGrp_iff_isDot.mp hb)))
    · by_cases ha : a.IsDot
      · exact Or.inl (Or.inr ⟨heq, ha, hg⟩)
      · exact Or.inr (congrArg (Sigma.mk w)
          (LayerElem.eq_of_gamma_eq_of_isGrp heq (LayerElem.not_isDot_iff_isGrp.mp ha) hg))

end ChainCarrier

/-- Extended strict order $<_u$ on a single layer $L_u$. -/
def layerOrderLt {u₁ : ℬ.κ} : LayerElem ℬ u₁ → LayerElem ℬ u₁ → Prop
  | .grp x, .grp y => x < y
  | .dot _ a, .dot _ b => a.1 < b.1
  | .dot _ a, .grp y => a.1 ≤ y
  | .grp x, .dot _ a => x < a.1

/-- Extended reflexive order $\le_u$ on a single layer $L_u$. -/
def layerOrderLe {u₁ : ℬ.κ} (x y : LayerElem ℬ u₁) : Prop :=
  layerOrderLt x y ∨ x = y

theorem layerOrderLt_iff_gamma {u₁ : ℬ.κ} (x y : LayerElem ℬ u₁) :
    layerOrderLt x y ↔ x.gamma < y.gamma ∨ (x.gamma = y.gamma ∧ x.IsDot ∧ y.IsGrp) := by
  cases x <;> cases y <;> simp [layerOrderLt, le_iff_lt_or_eq]

theorem layerOrderLe_iff_gamma {u₁ : ℬ.κ} (x y : LayerElem ℬ u₁) :
    layerOrderLe x y ↔ x.gamma < y.gamma ∨ (x.gamma = y.gamma ∧ (x.IsDot ∨ y.IsGrp)) := by
  rw [layerOrderLe, layerOrderLt_iff_gamma, ← ChainCarrier.lt_same_layer_iff]
  have heq : (x = y) ↔ ((⟨u₁, x⟩ : ChainCarrier ℬ) = ⟨u₁, y⟩) :=
    ⟨congrArg (Sigma.mk u₁), fun h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
  rw [heq, ← le_iff_lt_or_eq, ChainCarrier.le_same_layer_iff]

/-- Same-layer lift of `layerOrderLt` to `ChainCarrier ℬ`. -/
def sameLayerLt (x y : ChainCarrier ℬ) : Prop :=
  ∃ h : x.1 = y.1, layerOrderLt (h ▸ x.2) y.2

@[simp] theorem sameLayerLt_mk {w : ℬ.κ} (a b : LayerElem ℬ w) :
    sameLayerLt (⟨w, a⟩ : ChainCarrier ℬ) ⟨w, b⟩ ↔ layerOrderLt a b :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- Order on `ChainCarrier ℬ` defined via $\rho_{uv}$ and $<_{uv}$. -/
noncomputable def jenReprLt (x y : ChainCarrier ℬ) : Prop :=
  let w := max x.1 y.1
  sameLayerLt (rho w x) (rho w y) ∨ (rho w x = rho w y ∧ x.1 < y.1)

/-- Equivalence `(I)` between `chainLt` and `jenReprLt`. -/
theorem chainLt_iff_jenReprLt (x y : ChainCarrier ℬ) : x < y ↔ jenReprLt x y := by
  rw [ChainCarrier.lt_iff_chainLt]
  cases x with | mk x₁ x₂ => cases y with | mk y₁ y₂ =>
  rcases lt_trichotomy x₁ y₁ with huv | rfl | huv
  · have hmax : max x₁ y₁ = y₁ := max_eq_right huv.le
    simp only [jenReprLt, hmax, rho_mk_of_lt huv, rho_mk_self, sameLayerLt_mk]
    rw [chainLt, zeta_lt_iff_of_max_eq hmax huv.le (le_refl y₁),
      zeta_eq_iff_of_max_eq hmax huv.le (le_refl y₁)]
    constructor
    · rintro (hlt | ⟨heq, htie⟩)
      · exact Or.inl ((layerOrderLt_iff_gamma _ _).mpr
          (Or.inl (by simpa only [zeta_self, LayerElem.gamma_grp] using hlt)))
      · have hy : y₂.IsGrp := by
          rcases htie with ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first
            | exact hy | exact absurd h huv.ne | exact absurd h (lt_asymm huv)
        cases y₂ with
        | grp gy =>
          refine Or.inr ⟨congrArg (Sigma.mk y₁) (congrArg LayerElem.grp ?_), huv⟩
          simpa only [zeta_self, LayerElem.gamma_grp] using heq
        | dot hyu ay => exact absurd hy (LayerElem.not_isGrp_dot hyu ay)
    · rintro (hlt | ⟨heq, _⟩)
      · rw [layerOrderLt_iff_gamma] at hlt
        rcases hlt with h1 | ⟨_, hdot, _⟩
        · exact Or.inl (by simpa only [zeta_self, LayerElem.gamma_grp] using h1)
        · simp at hdot
      · have h2 : LayerElem.grp (zeta huv.le x₂) = y₂ := eq_of_heq (Sigma.mk.inj heq).2
        refine Or.inr ⟨(by
          simpa only [zeta_self, LayerElem.gamma_grp] using congrArg LayerElem.gamma h2),
          Or.inl ⟨huv, ?_⟩⟩
        rw [← h2]; exact LayerElem.isGrp_grp _
  · simp only [jenReprLt, max_self, rho_mk_self, sameLayerLt_mk, lt_irrefl, and_false, or_false,
      chainLt, zeta_max_self_lt_iff, zeta_max_self_eq_iff, false_and, true_and, false_or,
      layerOrderLt_iff_gamma]
  · have hmax : max x₁ y₁ = x₁ := max_eq_left huv.le
    simp only [jenReprLt, hmax, rho_mk_self, rho_mk_of_lt huv, sameLayerLt_mk, lt_asymm huv,
      and_false, or_false]
    rw [chainLt, zeta_lt_iff_of_max_eq hmax (le_refl x₁) huv.le,
      zeta_eq_iff_of_max_eq hmax (le_refl x₁) huv.le]
    constructor
    · rintro (hlt | ⟨heq, htie⟩)
      · exact (layerOrderLt_iff_gamma _ _).mpr
          (Or.inl (by simpa only [zeta_self, LayerElem.gamma_grp] using hlt))
      · have hx : x₂.IsDot := by
          rcases htie with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hx⟩ <;> first
            | exact absurd h (lt_asymm huv) | exact absurd h huv.ne' | exact hx
        exact (layerOrderLt_iff_gamma _ _).mpr (Or.inr ⟨by
          simpa only [zeta_self, LayerElem.gamma_grp] using heq, hx, LayerElem.isGrp_grp _⟩)
    · rintro hlt
      rw [layerOrderLt_iff_gamma] at hlt
      rcases hlt with h1 | ⟨h1, hxdot, _⟩
      · exact Or.inl (by simpa only [zeta_self, LayerElem.gamma_grp] using h1)
      · exact Or.inr ⟨by simpa only [zeta_self, LayerElem.gamma_grp] using h1,
          Or.inr (Or.inr ⟨huv, hxdot⟩)⟩

end OrderAndEquivalenceI

end Papers.arxiv_2312_05845
