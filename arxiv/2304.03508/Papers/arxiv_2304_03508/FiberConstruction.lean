module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JuAe Song, "$\boldsymbol{T}$-algebra
   homomorphisms between rational function semifields of tropical curves", arXiv:2304.03508,
   https://arxiv.org/abs/2304.03508. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03508.Morphisms

import Mathlib.Topology.Order.Compact

/-!
# Extremal Value Preservation, Fiber Sets $\mathrm{Max}'_x$, and Level-Set Structure

Formalization of Lemma 3.4 and Claims 3.5–3.11 of JuAe Song,
*$\boldsymbol{T}$-algebra homomorphisms between rational function semifields of tropical curves*
(`arXiv:2304.03508`):

1. **Preservation of extrema**: An injective $\boldsymbol{T}$-algebra
   homomorphism $\psi : \mathrm{Rat}(\Gamma_1) \to \mathrm{Rat}(\Gamma_2)$ preserves
   the global maximum (`sSup_eval_eq`) and minimum (`sInf_eval_eq`) of every rational function.
2. **Fiber loci $\mathrm{Max}'_x$**: For a finite point
   $x \in \Gamma_1 \setminus \Gamma_{1\infty}$,
   $\mathrm{Max}'_x := \{x' \in \Gamma_2 \mid \psi(\mathrm{CF}(\{x\}, l))(x') = 0\}$
   is nonempty and independent of $l \in \mathbb{R}_{>0} \cup \{\infty\}$ (`maxPrimeFinite`); for
   a point at infinity $x \in \Gamma_{1\infty}$,
   $\mathrm{Max}'_x := \{x' \in \Gamma_2 \mid
   \psi(\mathrm{CF}(\Gamma_1 \setminus (y, x], \infty))^{\odot(-1)}(x') = \infty\}$
   is nonempty and independent of $y$ (`maxPrimeInfty`).
3. **Pairwise disjointness**: Distinct points
   $x \neq y$ of $\Gamma_1$ have disjoint fiber loci
   $\mathrm{Max}'_x \cap \mathrm{Max}'_y = \varnothing$ (`pairwiseDisjoint_maxPrime`).
4. **Local constant-slope sublevel structure**: Critical values of
   piecewise integral-affine functions on $\Gamma_2$ are finite, isolating open sublevel regions
   where $\psi(\mathrm{CF}(\{x\}, \varepsilon))$ and
   $\psi(\mathrm{CF}(\Gamma_1 \setminus (y, x], \infty))^{\odot(-1)}$ are locally affine with
   nonzero integer slope (`exists_cfPoint_affine_level`, `exists_cfRayComplement_affine_level`).

## Main declarations

- `TropicalCurve.exists_eval_eq_sSup`, `TropicalCurve.exists_eval_eq_sInf`,
  `sSup_eval_eq`, `sInf_eval_eq`
- `maxPrimeFinite`, `mem_maxPrimeFinite_iff_cfPoint`, `nonempty_maxPrimeFinite`
- `maxPrimeInfty`, `mem_maxPrimeInfty_iff`, `nonempty_maxPrimeInfty`
- `maxPrime`, `nonempty_maxPrime`, `pairwiseDisjoint_maxPrime`
- `exists_cfPoint_affine_level`, `exists_cfRayComplement_affine_level`

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `\label{lem4}`: `sSup_eval_eq`, `sInf_eval_eq`.
  - `\label{cl1}`: `maxPrimeFinite`, `mem_maxPrimeFinite_iff_cfPoint`.
  - `\label{cl2}`: `maxPrimeInfty`, `mem_maxPrimeInfty_iff`.
  - `\label{cl3}`: `exists_cfPoint_affine_level`.
  - `\label{cl8}`: `exists_cfRayComplement_affine_level`.
  - `\label{cl4}`, `\label{cl11}`: `disjoint_maxPrimeFinite`,
    `disjoint_maxPrimeInfty`, `disjoint_maxPrimeInfty_maxPrimeFinite`, `pairwiseDisjoint_maxPrime`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter

universe u v

/-! ### 1. Attainment and Preservation of Global Extrema -/

namespace TropicalCurve

/-- Every rational function `f : Rat Γ` attains its supremum on the compact curve `Γ.ExtPoint`. -/
theorem exists_eval_eq_sSup (Γ : TropicalCurve.{u}) (f : Rat Γ) :
    ∃ x : Γ.ExtPoint, f.eval x = sSup (Set.range f.eval) := by
  obtain ⟨v₀⟩ := Γ.connected.nonempty
  have hne : (Set.range f.eval).Nonempty :=
    ⟨f.eval (.finite (.vertex v₀)), .finite (.vertex v₀), rfl⟩
  have hcomp : IsCompact (Set.range f.eval) := isCompact_range f.continuous_eval
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hcomp.exists_isMaxOn hne continuousOn_id
  refine ⟨x, le_antisymm (le_csSup (OrderTop.bddAbove _) (Set.mem_range_self x)) ?_⟩
  refine csSup_le hne ?_
  rintro _ ⟨y, rfl⟩
  exact hx ⟨y, rfl⟩

/-- Every rational function `f : Rat Γ` attains its infimum on the compact curve `Γ.ExtPoint`. -/
theorem exists_eval_eq_sInf (Γ : TropicalCurve.{u}) (f : Rat Γ) :
    ∃ x : Γ.ExtPoint, f.eval x = sInf (Set.range f.eval) := by
  obtain ⟨v₀⟩ := Γ.connected.nonempty
  have hne : (Set.range f.eval).Nonempty :=
    ⟨f.eval (.finite (.vertex v₀)), .finite (.vertex v₀), rfl⟩
  have hcomp : IsCompact (Set.range f.eval) := isCompact_range f.continuous_eval
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hcomp.exists_isMinOn hne continuousOn_id
  refine ⟨x, le_antisymm ?_ (csInf_le (OrderBot.bddBelow _) (Set.mem_range_self x))⟩
  refine le_csInf hne ?_
  rintro _ ⟨y, rfl⟩
  exact hx ⟨y, rfl⟩

lemma sSup_eval_le_coe_iff (Γ : TropicalCurve.{u}) (f : Rat Γ) (b : ℝ) :
    sSup (Set.range f.eval) ≤ (b : EReal) ↔
      f + algebraMap TropicalSemifield (Rat Γ) (ofReal b) =
        algebraMap TropicalSemifield (Rat Γ) (ofReal b) := by
  obtain ⟨v₀⟩ := Γ.connected.nonempty
  have hne : (Set.range f.eval).Nonempty :=
    ⟨f.eval (.finite (.vertex v₀)), .finite (.vertex v₀), rfl⟩
  constructor
  · intro hle
    apply Rat.ext_of_eval
    intro x
    rw [Rat.eval_add, Rat.eval_algebraMap_ofReal]
    exact max_eq_right ((le_csSup (OrderTop.bddAbove _) (Set.mem_range_self x)).trans hle)
  · intro heq
    refine csSup_le hne ?_
    rintro _ ⟨x, rfl⟩
    have hx := congrArg (fun h : Rat Γ ↦ h.eval x) heq
    rw [Rat.eval_add, Rat.eval_algebraMap_ofReal] at hx
    exact max_eq_right_iff.mp hx

end TropicalCurve

section ExtremaPreservation

variable {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}

/-- Lemma 3.4(1): An injective $\boldsymbol{T}$-algebra homomorphism
$\psi : \mathrm{Rat}(\Gamma_1) \to \mathrm{Rat}(\Gamma_2)$ preserves the maximum
value of every rational function $f \in \mathrm{Rat}(\Gamma_1)$. -/
theorem sSup_eval_eq (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    (hψ : Function.Injective ψ) (f : Rat Γ₁) :
    sSup (Set.range (ψ f).eval) = sSup (Set.range f.eval) := by
  have hcoe : ∀ b : ℝ, sSup (Set.range (ψ f).eval) ≤ (b : EReal) ↔
      sSup (Set.range f.eval) ≤ (b : EReal) := by
    intro b
    rw [Γ₂.sSup_eval_le_coe_iff, Γ₁.sSup_eval_le_coe_iff, ← AlgHom.commutes ψ (ofReal b),
      ← map_add ψ, hψ.eq_iff]
  obtain ⟨x₂, hx₂⟩ := Γ₂.exists_eval_eq_sSup (ψ f)
  obtain ⟨x₁, hx₁⟩ := Γ₁.exists_eval_eq_sSup f
  cases hv₂ : (ψ f).eval x₂ with
  | bot =>
    have hf0 : ψ f = 0 := Rat.ext_of_eval fun x ↦ le_antisymm
      ((le_csSup (OrderTop.bddAbove _) (Set.mem_range_self x)).trans (hx₂.symm.trans hv₂).le) bot_le
    have hf1 : f = 0 := hψ (hf0.trans (map_zero ψ).symm)
    subst hf1
    rw [← hx₂, hv₂, ← hx₁, Rat.eval_zero]
  | coe r₂ =>
    have hle1 : sSup (Set.range f.eval) ≤ (r₂ : EReal) :=
      (hcoe r₂).mp (hx₂.symm.trans hv₂).le
    cases hv₁ : f.eval x₁ with
    | bot =>
      have hf0 : f = 0 := Rat.ext_of_eval fun x ↦ le_antisymm
        ((le_csSup (OrderTop.bddAbove _) (Set.mem_range_self x)).trans
          (hx₁.symm.trans hv₁).le) bot_le
      subst hf0
      rw [map_zero, Rat.eval_zero] at hv₂
      cases hv₂
    | top =>
      rw [← hx₁, hv₁] at hle1
      exact absurd hle1 (not_le_of_gt (EReal.coe_lt_top r₂))
    | coe r₁ =>
      have hle1' : (r₁ : EReal) ≤ (r₂ : EReal) :=
        calc (r₁ : EReal) = f.eval x₁ := hv₁.symm
          _ = sSup (Set.range f.eval) := hx₁
          _ ≤ (r₂ : EReal) := hle1
      have hle2' : (r₂ : EReal) ≤ (r₁ : EReal) :=
        calc (r₂ : EReal) = (ψ f).eval x₂ := hv₂.symm
          _ = sSup (Set.range (ψ f).eval) := hx₂
          _ ≤ (r₁ : EReal) := (hcoe r₁).mpr (hx₁.symm.trans hv₁).le
      rw [← hx₂, hv₂, ← hx₁, hv₁, EReal.coe_eq_coe_iff]
      exact le_antisymm (EReal.coe_le_coe_iff.mp hle2') (EReal.coe_le_coe_iff.mp hle1')
  | top =>
    cases hv₁ : f.eval x₁ with
    | bot =>
      have hf0 : f = 0 := Rat.ext_of_eval fun x ↦ le_antisymm
        ((le_csSup (OrderTop.bddAbove _) (Set.mem_range_self x)).trans
          (hx₁.symm.trans hv₁).le) bot_le
      subst hf0
      rw [map_zero, Rat.eval_zero] at hv₂
      cases hv₂
    | coe r₁ =>
      have hle2 : sSup (Set.range (ψ f).eval) ≤ (r₁ : EReal) :=
        (hcoe r₁).mpr (hx₁.symm.trans hv₁).le
      rw [← hx₂, hv₂] at hle2
      exact absurd hle2 (not_le_of_gt (EReal.coe_lt_top r₁))
    | top =>
      rw [← hx₂, hv₂, ← hx₁, hv₁]

private lemma ereal_neg_le_neg_iff (a b : EReal) : -a ≤ -b ↔ b ≤ a := by
  cases a <;> cases b <;> simp [EReal.coe_le_coe_iff]

private lemma sInf_eq_neg_sSup_inv_of_ne_zero (Γ : TropicalCurve.{u}) {f : Rat Γ} (hf : f ≠ 0) :
    sInf (Set.range f.eval) = -sSup (Set.range f⁻¹.eval) := by
  obtain ⟨x₀, hx₀⟩ := Γ.exists_eval_eq_sInf f
  obtain ⟨y₀, hy₀⟩ := Γ.exists_eval_eq_sSup f⁻¹
  refine le_antisymm ?_ ?_
  · have h1 : f⁻¹.eval y₀ ≤ f⁻¹.eval x₀ := by
      rw [Rat.eval_inv _ _ hf, Rat.eval_inv _ _ hf, ereal_neg_le_neg_iff]
      exact hx₀ ▸ csInf_le (OrderBot.bddBelow _) (Set.mem_range_self y₀)
    rw [Rat.eval_inv _ _ hf, Rat.eval_inv _ _ hf] at h1
    rw [← hx₀, ← hy₀, Rat.eval_inv _ _ hf, ← ereal_neg_le_neg_iff, neg_neg]
    exact h1
  · have h1 : f⁻¹.eval x₀ ≤ f⁻¹.eval y₀ :=
      hy₀ ▸ le_csSup (OrderTop.bddAbove _) (Set.mem_range_self x₀)
    rw [Rat.eval_inv _ _ hf, Rat.eval_inv _ _ hf, ereal_neg_le_neg_iff] at h1
    rw [← hx₀, ← hy₀, Rat.eval_inv _ _ hf, neg_neg]
    exact h1

/-- Lemma 3.4(2): An injective $\boldsymbol{T}$-algebra homomorphism
$\psi : \mathrm{Rat}(\Gamma_1) \to \mathrm{Rat}(\Gamma_2)$ preserves the minimum
value of every rational function $f \in \mathrm{Rat}(\Gamma_1)$. -/
theorem sInf_eval_eq (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    (hψ : Function.Injective ψ) (f : Rat Γ₁) :
    sInf (Set.range (ψ f).eval) = sInf (Set.range f.eval) := by
  by_cases hf : f = 0
  · subst hf
    rw [map_zero]
    have hrange₁ : Set.range (0 : Rat Γ₁).eval = {⊥} := by
      obtain ⟨v₀⟩ := Γ₁.connected.nonempty
      ext y
      simp only [Set.mem_range, Rat.eval_zero, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨.finite (.vertex v₀), h.symm⟩⟩
    have hrange₂ : Set.range (0 : Rat Γ₂).eval = {⊥} := by
      obtain ⟨v₀⟩ := Γ₂.connected.nonempty
      ext y
      simp only [Set.mem_range, Rat.eval_zero, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨.finite (.vertex v₀), h.symm⟩⟩
    rw [hrange₂, hrange₁]
  · have hψf : ψ f ≠ 0 := fun h0 ↦ hf (hψ (h0.trans (map_zero ψ).symm))
    rw [sInf_eq_neg_sSup_inv_of_ne_zero Γ₂ hψf, sInf_eq_neg_sSup_inv_of_ne_zero Γ₁ hf,
      ← map_inv₀ ψ, sSup_eval_eq ψ hψ f⁻¹]

end ExtremaPreservation

/-! ### 2. Fiber Sets $\mathrm{Max}'_x$ -/

section FiberSets

variable {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}

/-- Fiber set $\mathrm{Max}'_x$ for a finite point
$x \in \Gamma_1 \setminus \Gamma_{1\infty}$, defined via $\mathrm{CF}(\{x\}, \infty)$ and
shown independent of $l > 0$ in Claim 3.5. -/
noncomputable def maxPrimeFinite (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    (p : Γ₁.graph.Point) : Set Γ₂.ExtPoint :=
  { x' : Γ₂.ExtPoint | (ψ (cfPointInf Γ₁ p)).eval x' = 0 }

lemma mem_maxPrimeFinite_iff {ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂}
    {p : Γ₁.graph.Point} {x' : Γ₂.ExtPoint} :
    x' ∈ maxPrimeFinite ψ p ↔ (ψ (cfPointInf Γ₁ p)).eval x' = 0 :=
  Iff.rfl

/-- Claim 3.5: For any $x \in \Gamma_1 \setminus \Gamma_{1\infty}$ and $l > 0$,
$\{ x' \in \Gamma_2 \mid \psi(\mathrm{CF}(\{x\}, l))(x') = 0 \} = \mathrm{Max}'_x$. -/
theorem mem_maxPrimeFinite_iff_cfPoint (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    (p : Γ₁.graph.Point) (l : ℝ) (hl : 0 < l) (x' : Γ₂.ExtPoint) :
    (ψ (cfPoint Γ₁ p l hl)).eval x' = 0 ↔ x' ∈ maxPrimeFinite ψ p := by
  rw [cfPoint_eq_cfPointInf_add_ofReal Γ₁ p l hl, map_add ψ, AlgHom.commutes ψ,
    Rat.eval_add, Rat.eval_algebraMap_ofReal, mem_maxPrimeFinite_iff]
  have hneg : ((-l : ℝ) : EReal) < 0 := by
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    linarith
  constructor
  · intro hmax
    rcases le_total ((ψ (cfPointInf Γ₁ p)).eval x') ((-l : ℝ) : EReal) with hle | hge
    · rw [max_eq_right hle] at hmax
      exact absurd hmax hneg.ne
    · rwa [max_eq_left hge] at hmax
  · intro h0
    rw [h0, max_eq_left hneg.le]

lemma sSup_eval_cfPointInf (Γ : TropicalCurve.{u}) (p : Γ.graph.Point) :
    sSup (Set.range (cfPointInf Γ p).eval) = 0 := by
  refine le_antisymm ?_ (le_csSup (OrderTop.bddAbove _) ⟨.finite p, by simp⟩)
  refine csSup_le ⟨0, .finite p, by simp⟩ ?_
  rintro _ ⟨x, rfl⟩
  cases x with
  | finite q =>
    rw [eval_cfPointInf_finite, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith [dist_nonneg (x := p) (y := q)]
  | infty r =>
    rw [eval_cfPointInf_infty]
    exact bot_le

/-- Nonemptiness of $\mathrm{Max}'_x$ for every finite point
$x \in \Gamma_1 \setminus \Gamma_{1\infty}$. -/
theorem nonempty_maxPrimeFinite (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    (hψ : Function.Injective ψ) (p : Γ₁.graph.Point) :
    (maxPrimeFinite ψ p).Nonempty := by
  obtain ⟨x', hx'⟩ := Γ₂.exists_eval_eq_sSup (ψ (cfPointInf Γ₁ p))
  rw [sSup_eval_eq ψ hψ, sSup_eval_cfPointInf] at hx'
  exact ⟨x', hx'⟩

/-- Fiber set $\mathrm{Max}'_x$ for a point at infinity $x = \infty_r \in \Gamma_{1\infty}$,
defined at $t_0 = 1$ and shown independent of the choice of $t > 0$ in Claim 3.6. -/
noncomputable def maxPrimeInfty (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    (r : Γ₁.Ray) : Set Γ₂.ExtPoint :=
  { x' : Γ₂.ExtPoint | (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)⁻¹).eval x' = ⊤ }

lemma mem_maxPrimeInfty_iff_one {ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂}
    {r : Γ₁.Ray} {x' : Γ₂.ExtPoint} :
    x' ∈ maxPrimeInfty ψ r ↔ (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)⁻¹).eval x' = ⊤ :=
  Iff.rfl

private lemma eval_cfRayComplement_inv_eq_top_iff_le
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (r : Γ₁.Ray) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) (x' : Γ₂.ExtPoint) :
    (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval x' = ⊤ ↔
      (ψ (cfRayComplement Γ₁ r t₂ (ht₁.trans_le hle))⁻¹).eval x' = ⊤ := by
  have hrel := congrArg ψ (cfRayComplement_inv_relation Γ₁ r ht₁ hle)
  rw [map_add ψ, map_one ψ, Algebra.smul_def, map_mul ψ, AlgHom.commutes ψ,
    ← Algebra.smul_def] at hrel
  have hev := congrArg (fun h : Rat Γ₂ ↦ h.eval x') hrel
  rw [Rat.eval_add, Rat.eval_one, Rat.eval_smul_ofReal] at hev
  constructor
  · intro h1
    rw [h1, EReal.coe_add_top, max_eq_left le_top] at hev
    exact hev.symm
  · intro h2
    rw [← hev, max_eq_top] at h2
    rcases h2 with htop | h0
    · by_contra hne
      cases hv : (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval x' with
      | bot => rw [hv] at htop; cases htop
      | coe c => rw [hv, ← EReal.coe_add] at htop; cases htop
      | top => exact hne hv
    · cases h0

/-- Claim 3.6: For any $x = \infty_r \in \Gamma_{1\infty}$ and any finite point
$y = \mathrm{rayMap}(r, t)$ ($t > 0$) on the unique incident ray,
$\{ x' \in \Gamma_2 \mid \psi(\mathrm{CF}(\Gamma_1 \setminus (y, x], \infty))^{\odot(-1)}(x')
= \infty \} = \mathrm{Max}'_x$. -/
theorem mem_maxPrimeInfty_iff (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    (r : Γ₁.Ray) (t : ℝ) (ht : 0 < t) (x' : Γ₂.ExtPoint) :
    (ψ (cfRayComplement Γ₁ r t ht)⁻¹).eval x' = ⊤ ↔ x' ∈ maxPrimeInfty ψ r := by
  rw [mem_maxPrimeInfty_iff_one]
  rcases le_total 1 t with h1t | ht1
  · exact (eval_cfRayComplement_inv_eq_top_iff_le ψ r zero_lt_one h1t x').symm
  · exact eval_cfRayComplement_inv_eq_top_iff_le ψ r ht ht1 x'

lemma sSup_eval_cfRayComplement_inv (Γ : TropicalCurve.{u}) (r : Γ.Ray) (t : ℝ) (ht : 0 < t) :
    sSup (Set.range (cfRayComplement Γ r t ht)⁻¹.eval) = ⊤ := by
  rw [eq_top_iff]
  refine le_csSup (OrderTop.bddAbove _) ⟨.infty r, ?_⟩
  rw [Rat.eval_inv _ _ (cfRayComplement_ne_zero Γ r t ht), eval_cfRayComplement_infty_self]
  rfl

/-- Nonemptiness of $\mathrm{Max}'_x$ for every point at infinity
$x \in \Gamma_{1\infty}$. -/
theorem nonempty_maxPrimeInfty (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    (hψ : Function.Injective ψ) (r : Γ₁.Ray) :
    (maxPrimeInfty ψ r).Nonempty := by
  obtain ⟨x', hx'⟩ := Γ₂.exists_eval_eq_sSup (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)⁻¹)
  rw [sSup_eval_eq ψ hψ, sSup_eval_cfRayComplement_inv] at hx'
  exact ⟨x', hx'⟩

/-- Unified fiber set $\mathrm{Max}'_x \subseteq \Gamma_2$ for any point $x \in \Gamma_1$. -/
noncomputable def maxPrime (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) :
    Γ₁.ExtPoint → Set Γ₂.ExtPoint
  | .finite p => maxPrimeFinite ψ p
  | .infty r => maxPrimeInfty ψ r

@[simp] lemma maxPrime_finite (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (p : Γ₁.graph.Point) :
    maxPrime ψ (.finite p) = maxPrimeFinite ψ p := rfl

@[simp] lemma maxPrime_infty (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (r : Γ₁.Ray) :
    maxPrime ψ (.infty r) = maxPrimeInfty ψ r := rfl

/-- Every point $x \in \Gamma_1$ has a nonempty fiber $\mathrm{Max}'_x \subseteq \Gamma_2$. -/
theorem nonempty_maxPrime (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    (hψ : Function.Injective ψ) (x : Γ₁.ExtPoint) :
    (maxPrime ψ x).Nonempty := by
  cases x with
  | finite p => exact nonempty_maxPrimeFinite ψ hψ p
  | infty r => exact nonempty_maxPrimeInfty ψ hψ r

/-! ### 3. Pairwise Disjointness of $\mathrm{Max}'_x$ -/

/-- Claim 3.9: Distinct finite points
$x \neq y \in \Gamma_1 \setminus \Gamma_{1\infty}$ have disjoint fiber sets
$\mathrm{Max}'_x \cap \mathrm{Max}'_y = \varnothing$. -/
theorem disjoint_maxPrimeFinite (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    {p q : Γ₁.graph.Point} (hpq : p ≠ q) :
    Disjoint (maxPrimeFinite ψ p) (maxPrimeFinite ψ q) := by
  rw [Set.disjoint_left]
  intro z' hzp hzq
  have hd : 0 < dist p q := dist_pos.mpr hpq
  let ε := dist p q / 2
  have hε : 0 < ε := half_pos hd
  have hid : (cfPoint Γ₁ p ε hε)⁻¹ + (cfPoint Γ₁ q ε hε)⁻¹ =
      algebraMap TropicalSemifield (Rat Γ₁) (ofReal ε) := by
    apply Rat.ext_of_finite_eval
    intro z
    rw [Rat.eval_add_finite, Rat.eval_inv_finite _ _ (cfPoint_ne_zero Γ₁ p ε hε),
      Rat.eval_inv_finite _ _ (cfPoint_ne_zero Γ₁ q ε hε), eval_cfPoint_finite,
      eval_cfPoint_finite, Rat.eval_algebraMap_ofReal, ← EReal.coe_neg, neg_neg,
      ← EReal.coe_neg, neg_neg]
    have htri := dist_triangle p z q
    rw [dist_comm z q] at htri
    rcases le_total ε (dist p z) with hp1 | hp1
    · rw [min_eq_right hp1, max_eq_left]
      exact EReal.coe_le_coe_iff.mpr (min_le_right _ _)
    · have hq1 : ε ≤ dist q z := by dsimp [ε] at hp1 ⊢; linarith
      rw [min_eq_right hq1, max_eq_right]
      exact EReal.coe_le_coe_iff.mpr (min_le_right _ _)
  have hψid := congrArg ψ hid
  rw [map_add ψ, map_inv₀ ψ, map_inv₀ ψ, AlgHom.commutes ψ] at hψid
  have hev := congrArg (fun h : Rat Γ₂ ↦ h.eval z') hψid
  have hfp : ψ (cfPoint Γ₁ p ε hε) ≠ 0 := by
    intro h0
    have he0 := congrArg (fun h : Rat Γ₂ ↦ h.eval z') h0
    rw [Rat.eval_zero, (mem_maxPrimeFinite_iff_cfPoint ψ p ε hε z').mpr hzp] at he0
    cases he0
  have hfq : ψ (cfPoint Γ₁ q ε hε) ≠ 0 := by
    intro h0
    have he0 := congrArg (fun h : Rat Γ₂ ↦ h.eval z') h0
    rw [Rat.eval_zero, (mem_maxPrimeFinite_iff_cfPoint ψ q ε hε z').mpr hzq] at he0
    cases he0
  rw [Rat.eval_add, Rat.eval_inv _ _ hfp, Rat.eval_inv _ _ hfq,
    (mem_maxPrimeFinite_iff_cfPoint ψ p ε hε z').mpr hzp,
    (mem_maxPrimeFinite_iff_cfPoint ψ q ε hε z').mpr hzq,
    Rat.eval_algebraMap_ofReal, neg_zero, max_self, ← EReal.coe_zero,
    EReal.coe_eq_coe_iff] at hev
  linarith

/-- Claim 3.10: Distinct points at infinity $x \neq y \in \Gamma_{1\infty}$
have disjoint fiber sets $\mathrm{Max}'_x \cap \mathrm{Max}'_y = \varnothing$. -/
theorem disjoint_maxPrimeInfty (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    {r₁ r₂ : Γ₁.Ray} (hr : r₁ ≠ r₂) :
    Disjoint (maxPrimeInfty ψ r₁) (maxPrimeInfty ψ r₂) := by
  rw [Set.disjoint_left]
  intro z' hz1 hz2
  have hid : cfRayComplement Γ₁ r₁ 1 zero_lt_one + cfRayComplement Γ₁ r₂ 1 zero_lt_one = 1 := by
    apply Rat.ext_of_finite_eval
    intro z
    rw [Rat.eval_add_finite, Rat.eval_one]
    cases z with
    | vertex _ | edge _ _ =>
      simp
    | ray r t =>
      by_cases h1 : r = r₁
      · subst h1
        by_cases h2 : r = r₂
        · exact absurd h2 hr
        · simp only [eval_cfRayComplement_ray_self, eval_cfRayComplement_ray_of_ne Γ₁ h2]
          rw [← EReal.coe_zero]
          exact max_eq_right (EReal.coe_le_coe_iff.mpr
            (neg_nonpos.mpr (le_max_left 0 (t.1 - 1))))
      · by_cases h2 : r = r₂
        · subst h2
          simp only [eval_cfRayComplement_ray_of_ne Γ₁ h1, eval_cfRayComplement_ray_self]
          rw [← EReal.coe_zero]
          exact max_eq_left (EReal.coe_le_coe_iff.mpr
            (neg_nonpos.mpr (le_max_left 0 (t.1 - 1))))
        · simp [h1, h2]
  have hψid := congrArg ψ hid
  rw [map_add ψ, map_one ψ] at hψid
  have hev := congrArg (fun h : Rat Γ₂ ↦ h.eval z') hψid
  have hf1 : ψ (cfRayComplement Γ₁ r₁ 1 zero_lt_one) ≠ 0 := by
    intro h0
    have hinv : (ψ (cfRayComplement Γ₁ r₁ 1 zero_lt_one))⁻¹ = 0 := by rw [h0, inv_zero]
    rw [← map_inv₀ ψ] at hinv
    have he0 := congrArg (fun h : Rat Γ₂ ↦ h.eval z') hinv
    rw [Rat.eval_zero, mem_maxPrimeInfty_iff_one.mp hz1] at he0
    cases he0
  have hf2 : ψ (cfRayComplement Γ₁ r₂ 1 zero_lt_one) ≠ 0 := by
    intro h0
    have hinv : (ψ (cfRayComplement Γ₁ r₂ 1 zero_lt_one))⁻¹ = 0 := by rw [h0, inv_zero]
    rw [← map_inv₀ ψ] at hinv
    have he0 := congrArg (fun h : Rat Γ₂ ↦ h.eval z') hinv
    rw [Rat.eval_zero, mem_maxPrimeInfty_iff_one.mp hz2] at he0
    cases he0
  have he1 : (ψ (cfRayComplement Γ₁ r₁ 1 zero_lt_one)).eval z' = ⊥ := by
    have h := mem_maxPrimeInfty_iff_one.mp hz1
    rw [map_inv₀ ψ, Rat.eval_inv _ _ hf1] at h
    have hneg := congrArg Neg.neg h
    rw [neg_neg] at hneg
    exact hneg
  have he2 : (ψ (cfRayComplement Γ₁ r₂ 1 zero_lt_one)).eval z' = ⊥ := by
    have h := mem_maxPrimeInfty_iff_one.mp hz2
    rw [map_inv₀ ψ, Rat.eval_inv _ _ hf2] at h
    have hneg := congrArg Neg.neg h
    rw [neg_neg] at hneg
    exact hneg
  rw [Rat.eval_add, Rat.eval_one, he1, he2, max_self] at hev
  cases hev

/-- Claim 3.11: A point at infinity $x \in \Gamma_{1\infty}$ and a finite point
$y \in \Gamma_1 \setminus \Gamma_{1\infty}$ have disjoint fiber sets
$\mathrm{Max}'_x \cap \mathrm{Max}'_y = \varnothing$. -/
theorem disjoint_maxPrimeInfty_maxPrimeFinite (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂)
    (r : Γ₁.Ray) (p : Γ₁.graph.Point) :
    Disjoint (maxPrimeInfty ψ r) (maxPrimeFinite ψ p) := by
  rw [Set.disjoint_left]
  intro z' hzr hzp
  let t₁ : ℝ := dist p (.vertex (Γ₁.graph.rayOrigin r)) + 2
  have ht₁ : 0 < t₁ := by
    dsimp [t₁]
    linarith [dist_nonneg (x := p) (y := .vertex (Γ₁.graph.rayOrigin r))]
  have hid : cfRayComplement Γ₁ r t₁ ht₁ +
      ofReal (-1) • (cfPoint Γ₁ p 1 zero_lt_one)⁻¹ = 1 := by
    apply Rat.ext_of_finite_eval
    intro z
    rw [Rat.eval_add_finite, Rat.eval_smul_ofReal_finite,
      Rat.eval_inv_finite _ _ (cfPoint_ne_zero Γ₁ p 1 zero_lt_one),
      eval_cfPoint_finite, Rat.eval_one, ← EReal.coe_neg, neg_neg, ← EReal.coe_add]
    cases z with
    | vertex v =>
      simp only [eval_cfRayComplement_vertex]
      rw [← EReal.coe_zero]
      exact max_eq_left (EReal.coe_le_coe_iff.mpr
        (by linarith [min_le_right (dist p (.vertex v)) (1 : ℝ)]))
    | edge e s =>
      simp only [eval_cfRayComplement_edge]
      rw [← EReal.coe_zero]
      exact max_eq_left (EReal.coe_le_coe_iff.mpr
        (by linarith [min_le_right (dist p (.edge e s)) (1 : ℝ)]))
    | ray r' t =>
      by_cases hrr' : r' = r
      · subst hrr'
        simp only [eval_cfRayComplement_ray_self]
        by_cases hlt : t.1 ≤ t₁
        · rw [max_eq_left (sub_nonpos.mpr hlt), neg_zero, EReal.coe_zero, ← EReal.coe_zero]
          exact max_eq_left (EReal.coe_le_coe_iff.mpr
            (by linarith [min_le_right (dist p (.ray r' t)) (1 : ℝ)]))
        · have hge : t₁ ≤ t.1 := (not_le.mp hlt).le
          have hdist : 1 ≤ dist p (.ray r' t) := by
            by_cases hp : p ∈ Γ₁.graph.openRaySet r'
            · obtain ⟨s, rfl⟩ := hp
              have hs0 : dist (Point.ray r' s : Γ₁.graph.Point) (.vertex (Γ₁.graph.rayOrigin r')) =
                  s.1 := by
                rw [← Γ₁.graph.rayMap_coe_Ioi r' s, ← Γ₁.graph.rayMap_zero r',
                  Γ₁.graph.dist_rayMap_eq_abs_sub r' s.2.le le_rfl, zero_sub, abs_neg,
                  abs_of_pos s.2]
              rw [← Γ₁.graph.rayMap_coe_Ioi r' s, ← Γ₁.graph.rayMap_coe_Ioi r' t,
                Γ₁.graph.dist_rayMap_eq_abs_sub r' s.2.le t.2.le,
                abs_of_nonneg (by dsimp [t₁] at hge; linarith)]
              dsimp [t₁] at hge; linarith
            · rw [dist_comm]
              have hle_ray := Γ₁.graph.le_dist_ray_of_notMem_openRaySet r' t hp
              have hnonneg : 0 ≤ dist p (.vertex (Γ₁.graph.rayOrigin r')) := dist_nonneg
              dsimp [t₁] at hge; linarith
          rw [min_eq_right hdist, max_eq_right (sub_nonneg.mpr hge),
            show (-1 + 1 : ℝ) = 0 by ring, ← EReal.coe_zero]
          exact max_eq_right (EReal.coe_le_coe_iff.mpr (by linarith))
      · simp only [eval_cfRayComplement_ray_of_ne Γ₁ hrr']
        rw [← EReal.coe_zero]
        exact max_eq_left (EReal.coe_le_coe_iff.mpr
          (by linarith [min_le_right (dist p (.ray r' t)) (1 : ℝ)]))
  have hψid := congrArg ψ hid
  rw [map_add ψ, map_one ψ, Algebra.smul_def, map_mul ψ, AlgHom.commutes ψ,
    ← Algebra.smul_def, map_inv₀ ψ] at hψid
  have hev := congrArg (fun h : Rat Γ₂ ↦ h.eval z') hψid
  have hfr : ψ (cfRayComplement Γ₁ r t₁ ht₁) ≠ 0 := by
    intro h0
    have hinv : (ψ (cfRayComplement Γ₁ r t₁ ht₁))⁻¹ = 0 := by rw [h0, inv_zero]
    rw [← map_inv₀ ψ] at hinv
    have he0 := congrArg (fun h : Rat Γ₂ ↦ h.eval z') hinv
    rw [Rat.eval_zero, (mem_maxPrimeInfty_iff ψ r t₁ ht₁ z').mpr hzr] at he0
    cases he0
  have hfp : ψ (cfPoint Γ₁ p 1 zero_lt_one) ≠ 0 := by
    intro h0
    have he0 := congrArg (fun h : Rat Γ₂ ↦ h.eval z') h0
    rw [Rat.eval_zero, (mem_maxPrimeFinite_iff_cfPoint ψ p 1 zero_lt_one z').mpr hzp] at he0
    cases he0
  have her : (ψ (cfRayComplement Γ₁ r t₁ ht₁)).eval z' = ⊥ := by
    have h := (mem_maxPrimeInfty_iff ψ r t₁ ht₁ z').mpr hzr
    rw [map_inv₀ ψ, Rat.eval_inv _ _ hfr] at h
    have hneg := congrArg Neg.neg h
    rw [neg_neg] at hneg
    exact hneg
  rw [Rat.eval_add, Rat.eval_smul_ofReal, Rat.eval_inv _ _ hfp,
    (mem_maxPrimeFinite_iff_cfPoint ψ p 1 zero_lt_one z').mpr hzp,
    her, Rat.eval_one, neg_zero, add_zero, max_eq_right bot_le,
    ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hev
  norm_num at hev

/-- Pairwise disjointness of $\mathrm{Max}'_x$ across all points $x \in \Gamma_1$. -/
theorem pairwiseDisjoint_maxPrime (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) :
    Pairwise fun x y : Γ₁.ExtPoint ↦ Disjoint (maxPrime ψ x) (maxPrime ψ y) := by
  intro x y hxy
  cases x with
  | finite p =>
    cases y with
    | finite q =>
      exact disjoint_maxPrimeFinite ψ fun h ↦ hxy (congrArg TropicalCurve.ExtPoint.finite h)
    | infty r =>
      exact (disjoint_maxPrimeInfty_maxPrimeFinite ψ r p).symm
  | infty r =>
    cases y with
    | finite p =>
      exact disjoint_maxPrimeInfty_maxPrimeFinite ψ r p
    | infty r₂ =>
      exact disjoint_maxPrimeInfty ψ fun h ↦ hxy (congrArg TropicalCurve.ExtPoint.infty h)

end FiberSets

/-! ### 4. Critical-Value Isolation & Local Affine Sublevels -/

section SublevelStructure

variable {Γ : TropicalCurve.{u}}

private lemma exists_neg_sublevel_without_critical (g' : NonzeroRat Γ) :
    ∃ ε > 0,
      (∀ v : Γ.V, ¬ (-ε < g'.toFun (.vertex v) ∧ g'.toFun (.vertex v) < 0)) ∧
      (∀ r : Γ.Ray, g'.rayTerminalSlope r = 0 →
        ¬ (-ε < g'.rayTerminalIntercept r ∧ g'.rayTerminalIntercept r < 0)) ∧
      (∀ e : Γ.BEdge, ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Set.Ioo 0 (Γ.graph.edgeLen e) ∧
        (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ Γ.graph.edgeLen e →
          Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
          ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, g'.toFun (Γ.graph.edgeMap e t) = m * t + c) ∧
        (∀ s ∈ S, ¬ (-ε < g'.toFun (Γ.graph.edgeMap e s) ∧
          g'.toFun (Γ.graph.edgeMap e s) < 0))) ∧
      (∀ r : Γ.Ray, ∃ (R : ℝ) (S : Finset ℝ), 0 ≤ R ∧ (↑S : Set ℝ) ⊆ Set.Ioo 0 R ∧
        (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ R → Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
          ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, g'.toFun (Γ.graph.rayMap r t) = m * t + c) ∧
        (∀ t ≥ R, g'.toFun (Γ.graph.rayMap r t) =
          (g'.rayTerminalSlope r : ℝ) * t + g'.rayTerminalIntercept r) ∧
        ¬ (-ε < g'.toFun (Γ.graph.rayMap r R) ∧ g'.toFun (Γ.graph.rayMap r R) < 0) ∧
        (∀ s ∈ S, ¬ (-ε < g'.toFun (Γ.graph.rayMap r s) ∧
          g'.toFun (Γ.graph.rayMap r s) < 0))) := by
  classical
  have hE_data : ∀ e : Γ.BEdge, ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Set.Ioo 0 (Γ.graph.edgeLen e) ∧
      ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ Γ.graph.edgeLen e →
        Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
        ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, g'.toFun (Γ.graph.edgeMap e t) = m * t + c :=
    fun e ↦ (g'.piecewiseIntegralAffine.1.1 e).2
  have hR_data : ∀ r : Γ.Ray, ∃ (R : ℝ) (S : Finset ℝ), 0 ≤ R ∧ (↑S : Set ℝ) ⊆ Set.Ioo 0 R ∧
      (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ R → Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
        ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, g'.toFun (Γ.graph.rayMap r t) = m * t + c) ∧
      (∀ t ≥ R, g'.toFun (Γ.graph.rayMap r t) =
        (g'.rayTerminalSlope r : ℝ) * t + g'.rayTerminalIntercept r) := by
    intro r
    obtain ⟨R₁, hR₁, hPA, k, b, htail₁⟩ := g'.piecewiseIntegralAffine.1.2 r
    obtain ⟨R₂, _, htail₂⟩ := g'.eventually_eq_rayTerminal r
    let T := max R₁ R₂
    have hT1 := (htail₁ T (le_max_left R₁ R₂)).symm.trans (htail₂ T (le_max_right R₁ R₂))
    have hT2 := (htail₁ (T + 1) (by dsimp [T]; linarith [le_max_left R₁ R₂])).symm.trans
      (htail₂ (T + 1) (by dsimp [T]; linarith [le_max_right R₁ R₂]))
    have hk : k = (g'.rayTerminalSlope r : ℝ) := by linarith
    have hb : b = g'.rayTerminalIntercept r := by rw [hk] at hT1; linarith
    refine ⟨R₁, hPA.2.choose, hR₁, hPA.2.choose_spec.1, hPA.2.choose_spec.2, fun t ht ↦ ?_⟩
    have h := htail₁ t ht
    dsimp only at h
    rw [h, hk, hb]
  let valsV : Finset ℝ := Finset.univ.image (fun v : Γ.V ↦ g'.toFun (.vertex v))
  let valsR0 : Finset ℝ :=
    (Finset.univ.filter (fun r : Γ.Ray ↦ g'.rayTerminalSlope r = 0)).image
      (fun r : Γ.Ray ↦ g'.rayTerminalIntercept r)
  let valsE : Finset ℝ :=
    Finset.univ.biUnion fun e : Γ.BEdge ↦
      (hE_data e).choose.image (fun s ↦ g'.toFun (Γ.graph.edgeMap e s))
  let valsR : Finset ℝ :=
    Finset.univ.biUnion fun r : Γ.Ray ↦
      insert (g'.toFun (Γ.graph.rayMap r (hR_data r).choose))
        ((hR_data r).choose_spec.choose.image (fun s ↦ g'.toFun (Γ.graph.rayMap r s)))
  let critNeg : Finset ℝ := (valsV ∪ valsR0 ∪ valsE ∪ valsR).filter (fun x ↦ x < 0)
  let negPos : Finset ℝ := critNeg.image (fun x ↦ -x)
  let ε : ℝ := if h : negPos.Nonempty then negPos.min' h / 2 else 1
  have hε : 0 < ε := by
    dsimp [ε]
    split_ifs with hne
    · have hm := Finset.mem_image.mp (negPos.min'_mem hne)
      obtain ⟨x, hx, _⟩ := hm
      have hxlt : x < 0 := (Finset.mem_filter.mp hx).2
      linarith
    · exact zero_lt_one
  have hnot_crit : ∀ x ∈ valsV ∪ valsR0 ∪ valsE ∪ valsR, ¬ (-ε < x ∧ x < 0) := by
    intro x hx ⟨hgt, hlt⟩
    have hmem : -x ∈ negPos :=
      Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩, rfl⟩
    have hne : negPos.Nonempty := ⟨-x, hmem⟩
    have hmin : negPos.min' hne ≤ -x := negPos.min'_le (-x) hmem
    have hε_eq : ε = negPos.min' hne / 2 := by simp only [ε, hne, ↓reduceDIte]
    linarith
  refine ⟨ε, hε, ?_, ?_, ?_, ?_⟩
  · intro v
    exact hnot_crit _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))))
  · intro r hr0
    exact hnot_crit _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩, rfl⟩))))
  · intro e
    refine ⟨(hE_data e).choose, (hE_data e).choose_spec.1, (hE_data e).choose_spec.2,
      fun s hs ↦ ?_⟩
    exact hnot_crit _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image_of_mem _ hs⟩)))
  · intro r
    refine ⟨(hR_data r).choose, (hR_data r).choose_spec.choose,
      (hR_data r).choose_spec.choose_spec.1, (hR_data r).choose_spec.choose_spec.2.1,
      (hR_data r).choose_spec.choose_spec.2.2.1, (hR_data r).choose_spec.choose_spec.2.2.2,
      ?_, fun s hs ↦ ?_⟩
    · exact hnot_crit _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_insert_self _ _⟩))
    · exact hnot_crit _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs)⟩))

private lemma exists_affine_nonzero_slope_of_no_crit_Icc {L : ℝ} {f : ℝ → ℝ}
    (hint : ∀ t ∈ Set.Ico 0 L, rightSlopeOnIcc 0 L f t ∈ Set.range ((↑) : ℤ → ℝ))
    {S : Finset ℝ} (hSsub : (↑S : Set ℝ) ⊆ Set.Ioo 0 L)
    (hS : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ L → Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
      ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, f t = m * t + c)
    {P : ℝ → Prop} (hno0 : ¬ P (f 0))
    (hnoS : ∀ s ∈ S, ¬ P (f s))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 L) (hP : P (f t₀)) :
    ∃ (u v : ℝ) (m : ℤ) (c : ℝ),
      0 ≤ u ∧ u < t₀ ∧ t₀ < v ∧ v ≤ L ∧ m ≠ 0 ∧
      ∀ t ∈ Set.Icc u v, f t = (m : ℝ) * t + c := by
  classical
  have ht₀S : t₀ ∉ S := fun h ↦ hnoS t₀ h hP
  let Lset := S.filter (fun s ↦ s < t₀)
  let Rset := S.filter (fun s ↦ t₀ < s)
  let u : ℝ := if h : Lset.Nonempty then Lset.max' h else 0
  let v : ℝ := if h : Rset.Nonempty then Rset.min' h else L
  have hu0 : 0 ≤ u := by
    dsimp [u]
    split_ifs with h
    · exact (hSsub (Finset.mem_filter.mp (Lset.max'_mem h)).1).1.le
    · exact le_rfl
  have hut₀ : u < t₀ := by
    dsimp [u]
    split_ifs with h
    · exact (Finset.mem_filter.mp (Lset.max'_mem h)).2
    · exact ht₀.1
  have ht₀v : t₀ < v := by
    dsimp [v]
    split_ifs with h
    · exact (Finset.mem_filter.mp (Rset.min'_mem h)).2
    · exact ht₀.2
  have hvL : v ≤ L := by
    dsimp [v]
    split_ifs with h
    · exact (hSsub (Finset.mem_filter.mp (Rset.min'_mem h)).1).2.le
    · exact le_rfl
  have hdisj : Disjoint (↑S : Set ℝ) (Set.Ioo u v) := by
    rw [Set.disjoint_left]
    intro s hsS hsI
    have hs : s ∈ S := Finset.mem_coe.mp hsS
    rcases lt_trichotomy s t₀ with hlt' | rfl | hgt'
    · have hmem : s ∈ Lset := Finset.mem_filter.mpr ⟨hs, hlt'⟩
      have hne : Lset.Nonempty := ⟨s, hmem⟩
      have hle : s ≤ u := by simp only [u, hne, ↓reduceDIte]; exact Lset.le_max' s hmem
      linarith [hsI.1]
    · exact ht₀S hs
    · have hmem : s ∈ Rset := Finset.mem_filter.mpr ⟨hs, hgt'⟩
      have hne : Rset.Nonempty := ⟨s, hmem⟩
      have hle : v ≤ s := by simp only [v, hne, ↓reduceDIte]; exact Rset.min'_le s hmem
      linarith [hsI.2]
  have huv : u < v := lt_trans hut₀ ht₀v
  obtain ⟨m, c, hmc⟩ := hS u v hu0 huv hvL hdisj
  obtain ⟨k, hk⟩ := hint u ⟨hu0, huv.trans_le hvL⟩
  have hslope : rightSlopeOnIcc 0 L f u = m :=
    rightSlopeOnIcc_eq_of_eq_mul_add hu0 hvL le_rfl huv hmc
  have hkm : (k : ℝ) = m := hk.trans hslope
  have hkne : k ≠ 0 := by
    intro hk0
    have hm0 : m = 0 := by rw [← hkm, hk0, Int.cast_zero]
    have hfu : f u = f t₀ := by
      rw [hmc u ⟨le_rfl, huv.le⟩, hmc t₀ ⟨hut₀.le, ht₀v.le⟩, hm0]; ring
    dsimp [u] at hfu
    split_ifs at hfu with h
    · exact hnoS (Lset.max' h) (Finset.mem_filter.mp (Lset.max'_mem h)).1 (hfu ▸ hP)
    · exact hno0 (hfu ▸ hP)
  refine ⟨u, v, k, c, hu0, hut₀, ht₀v, hvL, hkne, fun t ht ↦ ?_⟩
  rw [hmc t ht, hkm]

private lemma exists_affine_nonzero_slope_of_no_crit_Ici {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf : IsPiecewiseAffineOnIci f)
    (hint : ∀ t ≥ 0, rightSlopeOnIci f t ∈ Set.range ((↑) : ℤ → ℝ))
    {S : Finset ℝ} (hSsub : (↑S : Set ℝ) ⊆ Set.Ioo 0 R)
    (hS : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ R → Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
      ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, f t = m * t + c)
    {k_inf : ℤ} {b_inf : ℝ}
    (htail : ∀ t ≥ R, f t = (k_inf : ℝ) * t + b_inf)
    {P : ℝ → Prop} (hno0 : ¬ P (f 0))
    (hnoR : ¬ P (f R))
    (hnoS : ∀ s ∈ S, ¬ P (f s))
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hP : P (f t₀)) :
    ∃ (u v : ℝ) (m : ℤ) (c : ℝ),
      0 ≤ u ∧ u < t₀ ∧ t₀ < v ∧ m ≠ 0 ∧
      ∀ t ∈ Set.Icc u v, f t = (m : ℝ) * t + c := by
  classical
  let B := max (R + 1) (t₀ + 1)
  have ht₀B : t₀ ∈ Set.Ioo 0 B :=
    ⟨ht₀, (by linarith : t₀ < t₀ + 1).trans_le (le_max_right _ _)⟩
  have hB_gt_R : R < B := (by linarith : R < R + 1).trans_le (le_max_left _ _)
  let S' : Finset ℝ := if 0 < R then insert R S else S
  have hS'sub : (↑S' : Set ℝ) ⊆ Set.Ioo 0 B := by
    dsimp [S']
    split_ifs with hRpos
    · intro x hx
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxS
      · exact ⟨hRpos, hB_gt_R⟩
      · exact ⟨(hSsub hxS).1, (hSsub hxS).2.trans hB_gt_R⟩
    · intro x hx
      exact ⟨(hSsub hx).1, (hSsub hx).2.trans hB_gt_R⟩
  have hS' : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ B → Disjoint (↑S' : Set ℝ) (Set.Ioo u v) →
      ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, f t = m * t + c := by
    intro u v hu huv hv hdisj
    rcases le_or_gt v R with hvR | hvR
    · have hdisjS : Disjoint (↑S : Set ℝ) (Set.Ioo u v) := by
        refine hdisj.mono_left ?_
        dsimp [S']
        split_ifs
        · exact Finset.coe_subset.mpr (Finset.subset_insert _ _)
        · exact fun _ h ↦ h
      exact hS u v hu huv hvR hdisjS
    · rcases le_or_gt R u with huR | huR
      · exact ⟨(k_inf : ℝ), b_inf, fun t ht ↦ htail t (huR.trans ht.1)⟩
      · exfalso
        have hRpos : 0 < R := hu.trans_lt huR
        have hRmem : R ∈ (↑S' : Set ℝ) := by
          simp only [S', hRpos, ↓reduceIte, Finset.mem_coe, Finset.mem_insert, true_or]
        exact Set.disjoint_left.mp hdisj hRmem ⟨huR, hvR⟩
  have hnoS' : ∀ s ∈ S', ¬ P (f s) := by
    intro s hs
    dsimp [S'] at hs
    split_ifs at hs
    · rcases Finset.mem_insert.mp hs with rfl | hsS
      · exact hnoR
      · exact hnoS s hsS
    · exact hnoS s hs
  have hintB : ∀ t ∈ Set.Ico 0 B, rightSlopeOnIcc 0 B f t ∈ Set.range ((↑) : ℤ → ℝ) := by
    intro t ht
    rw [← rightSlopeOnIci_eq_Icc hf ht.1 ht.2]
    exact hint t ht.1
  obtain ⟨u, v, m, c, hu0, hut₀, ht₀v, _, hmne, hmc⟩ :=
    exists_affine_nonzero_slope_of_no_crit_Icc hintB hS'sub hS' hno0 hnoS' ht₀B hP
  exact ⟨u, v, m, c, hu0, hut₀, ht₀v, hmne, hmc⟩

/-- Local non-constant affine condition for `f : Rat Γ` at `x : Γ.ExtPoint`: `x` is a $2$-valent
finite interior point of a bounded edge or ray on an open neighborhood of which `f.eval (.finite _)`
is affine with nonzero integer slope `m ≠ 0`. -/
def IsLocallyAffineNonzeroSlope (f : Rat Γ) (x : Γ.ExtPoint) : Prop :=
  (∃ (e : Γ.BEdge) (t₀ : Set.Ioo (0 : ℝ) (Γ.graph.edgeLen e)),
    x = .finite (.edge e t₀) ∧
    ∃ (u v : ℝ) (m : ℤ) (c : ℝ),
      0 ≤ u ∧ u < t₀.1 ∧ t₀.1 < v ∧ v ≤ Γ.graph.edgeLen e ∧ m ≠ 0 ∧
      ∀ t ∈ Set.Icc u v, f.eval (.finite (Γ.graph.edgeMap e t)) = (((m : ℝ) * t + c : ℝ) : EReal)) ∨
  (∃ (r : Γ.Ray) (t₀ : Set.Ioi (0 : ℝ)),
    x = .finite (.ray r t₀) ∧
    ∃ (u v : ℝ) (m : ℤ) (c : ℝ),
      0 ≤ u ∧ u < t₀.1 ∧ t₀.1 < v ∧ m ≠ 0 ∧
      ∀ t ∈ Set.Icc u v, f.eval (.finite (Γ.graph.rayMap r t)) = (((m : ℝ) * t + c : ℝ) : EReal))

/-- If `f` is locally affine with nonzero integer slope at `x`, then for any `η > 0` there exist
points `y₁, y₂` within distance `< η` of `x` where `f` takes strictly smaller and strictly larger
values than `f.eval x`. -/
theorem IsLocallyAffineNonzeroSlope.exists_strict_lt_and_gt {f : Rat Γ} {x : Γ.ExtPoint}
    (haff : IsLocallyAffineNonzeroSlope f x) {η : ℝ} (hη : 0 < η) :
    ∃ (q₁ q₂ : Γ.graph.Point) (p : Γ.graph.Point),
      x = .finite p ∧ dist p q₁ < η ∧ dist p q₂ < η ∧
      f.eval (.finite q₁) < f.eval x ∧ f.eval x < f.eval (.finite q₂) := by
  rcases haff with ⟨e, t₀, rfl, u, v, m, c, hu0, hut₀, ht₀v, hvL, hmne, hmc⟩ |
    ⟨r, t₀, rfl, u, v, m, c, hu0, hut₀, ht₀v, hmne, hmc⟩
  · let δ := min (η / 2) (min (t₀.1 - u) (v - t₀.1) / 2)
    have hδ : 0 < δ := lt_min (half_pos hη) (half_pos (lt_min (by linarith) (by linarith)))
    have hδ1 : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
    have hδu : u ≤ t₀.1 - δ := by
      have h1 : δ ≤ min (t₀.1 - u) (v - t₀.1) / 2 := min_le_right _ _
      have h2 : min (t₀.1 - u) (v - t₀.1) ≤ t₀.1 - u := min_le_left _ _
      linarith
    have hδv : t₀.1 + δ ≤ v := by
      have h1 : δ ≤ min (t₀.1 - u) (v - t₀.1) / 2 := min_le_right _ _
      have h2 : min (t₀.1 - u) (v - t₀.1) ≤ v - t₀.1 := min_le_right _ _
      linarith
    let a := Γ.graph.edgeMap e (t₀.1 - δ)
    let b := Γ.graph.edgeMap e (t₀.1 + δ)
    have hda : dist (Point.edge e t₀ : Γ.graph.Point) a < η := by
      rw [← Γ.graph.edgeMap_coe_Ioo e t₀]
      exact (Γ.graph.dist_edgeMap_le e t₀.1 (t₀.1 - δ)).trans_lt
        (by rw [show t₀.1 - δ - t₀.1 = -δ by ring, abs_neg, abs_of_pos hδ]; exact hδ1)
    have hdb : dist (Point.edge e t₀ : Γ.graph.Point) b < η := by
      rw [← Γ.graph.edgeMap_coe_Ioo e t₀]
      exact (Γ.graph.dist_edgeMap_le e t₀.1 (t₀.1 + δ)).trans_lt
        (by rw [show t₀.1 + δ - t₀.1 = δ by ring, abs_of_pos hδ]; exact hδ1)
    have ht₀_eq : f.eval (.finite (.edge e t₀)) = (((m : ℝ) * t₀.1 + c : ℝ) : EReal) := by
      rw [← Γ.graph.edgeMap_coe_Ioo e t₀]
      exact hmc t₀.1 ⟨hut₀.le, ht₀v.le⟩
    have ha_eq : f.eval (.finite a) = (((m : ℝ) * (t₀.1 - δ) + c : ℝ) : EReal) :=
      hmc (t₀.1 - δ) ⟨hδu, by linarith⟩
    have hb_eq : f.eval (.finite b) = (((m : ℝ) * (t₀.1 + δ) + c : ℝ) : EReal) :=
      hmc (t₀.1 + δ) ⟨by linarith, hδv⟩
    rcases lt_or_gt_of_ne hmne with hmneg | hmpos
    · have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hmneg
      refine ⟨b, a, .edge e t₀, rfl, hdb, hda, ?_, ?_⟩
      · rw [hb_eq, ht₀_eq, EReal.coe_lt_coe_iff]; nlinarith
      · rw [ha_eq, ht₀_eq, EReal.coe_lt_coe_iff]; nlinarith
    · have hmR : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr hmpos
      refine ⟨a, b, .edge e t₀, rfl, hda, hdb, ?_, ?_⟩
      · rw [ha_eq, ht₀_eq, EReal.coe_lt_coe_iff]; nlinarith
      · rw [hb_eq, ht₀_eq, EReal.coe_lt_coe_iff]; nlinarith
  · let δ := min (η / 2) (min (t₀.1 - u) (v - t₀.1) / 2)
    have hδ : 0 < δ := lt_min (half_pos hη) (half_pos (lt_min (by linarith) (by linarith)))
    have hδ1 : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
    have hδu : u ≤ t₀.1 - δ := by
      have h1 : δ ≤ min (t₀.1 - u) (v - t₀.1) / 2 := min_le_right _ _
      have h2 : min (t₀.1 - u) (v - t₀.1) ≤ t₀.1 - u := min_le_left _ _
      linarith
    have hδv : t₀.1 + δ ≤ v := by
      have h1 : δ ≤ min (t₀.1 - u) (v - t₀.1) / 2 := min_le_right _ _
      have h2 : min (t₀.1 - u) (v - t₀.1) ≤ v - t₀.1 := min_le_right _ _
      linarith
    let a := Γ.graph.rayMap r (t₀.1 - δ)
    let b := Γ.graph.rayMap r (t₀.1 + δ)
    have hda : dist (Point.ray r t₀ : Γ.graph.Point) a < η := by
      rw [← Γ.graph.rayMap_coe_Ioi r t₀]
      exact (Γ.graph.dist_rayMap_le r t₀.1 (t₀.1 - δ)).trans_lt
        (by rw [show t₀.1 - δ - t₀.1 = -δ by ring, abs_neg, abs_of_pos hδ]; exact hδ1)
    have hdb : dist (Point.ray r t₀ : Γ.graph.Point) b < η := by
      rw [← Γ.graph.rayMap_coe_Ioi r t₀]
      exact (Γ.graph.dist_rayMap_le r t₀.1 (t₀.1 + δ)).trans_lt
        (by rw [show t₀.1 + δ - t₀.1 = δ by ring, abs_of_pos hδ]; exact hδ1)
    have ht₀_eq : f.eval (.finite (.ray r t₀)) = (((m : ℝ) * t₀.1 + c : ℝ) : EReal) := by
      rw [← Γ.graph.rayMap_coe_Ioi r t₀]
      exact hmc t₀.1 ⟨hut₀.le, ht₀v.le⟩
    have ha_eq : f.eval (.finite a) = (((m : ℝ) * (t₀.1 - δ) + c : ℝ) : EReal) :=
      hmc (t₀.1 - δ) ⟨hδu, by linarith⟩
    have hb_eq : f.eval (.finite b) = (((m : ℝ) * (t₀.1 + δ) + c : ℝ) : EReal) :=
      hmc (t₀.1 + δ) ⟨by linarith, hδv⟩
    rcases lt_or_gt_of_ne hmne with hmneg | hmpos
    · have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hmneg
      refine ⟨b, a, .ray r t₀, rfl, hdb, hda, ?_, ?_⟩
      · rw [hb_eq, ht₀_eq, EReal.coe_lt_coe_iff]; nlinarith
      · rw [ha_eq, ht₀_eq, EReal.coe_lt_coe_iff]; nlinarith
    · have hmR : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr hmpos
      refine ⟨a, b, .ray r t₀, rfl, hda, hdb, ?_, ?_⟩
      · rw [ha_eq, ht₀_eq, EReal.coe_lt_coe_iff]; nlinarith
      · rw [hb_eq, ht₀_eq, EReal.coe_lt_coe_iff]; nlinarith

/-- Claim 3.7: For any finite point $p \in \Gamma_1 \setminus \Gamma_{1\infty}$,
there exists $\varepsilon > 0$ such that for all $0 < l \le \varepsilon$,
$f_l := \psi(\mathrm{CF}(\{p\}, l))$ takes values in $[-l, 0]$, vanishes precisely on
$\mathrm{Max}'_p$, is constant $-l$ outside $\{x' \mid -l < f_l(x')\}$, and is locally
affine with nonzero integer slope at every point of $\{x' \mid -l < f_l(x') < 0\}$. -/
theorem exists_cfPoint_affine_level {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (p : Γ₁.graph.Point) :
    ∃ ε > 0,
      ∀ (l : ℝ) (hl : 0 < l), l ≤ ε →
        (∀ x' : Γ₂.ExtPoint,
          ((-l : ℝ) : EReal) ≤ (ψ (cfPoint Γ₁ p l hl)).eval x' ∧
            (ψ (cfPoint Γ₁ p l hl)).eval x' ≤ 0) ∧
        (∀ x' : Γ₂.ExtPoint,
          ((-l : ℝ) : EReal) < (ψ (cfPoint Γ₁ p l hl)).eval x' ∧
            (ψ (cfPoint Γ₁ p l hl)).eval x' < 0 →
          IsLocallyAffineNonzeroSlope (ψ (cfPoint Γ₁ p l hl)) x') := by
  have hne0 : ψ (cfPointInf Γ₁ p) ≠ 0 := by
    intro h0
    exact cfPointInf_ne_zero Γ₁ p (hψ (h0.trans (map_zero ψ).symm))
  rcases hg : ψ (cfPointInf Γ₁ p) with ⟨_ | g'⟩
  · exact absurd hg hne0
  · have hsup0 : sSup (Set.range (ψ (cfPointInf Γ₁ p)).eval) = 0 := by
      rw [sSup_eval_eq ψ hψ, sSup_eval_cfPointInf]
    obtain ⟨ε, hε, hV, hR0, hE, hR⟩ := exists_neg_sublevel_without_critical g'
    refine ⟨ε, hε, fun l hl hle ↦ ?_⟩
    have heval : ∀ z' : Γ₂.ExtPoint,
        (ψ (cfPoint Γ₁ p l hl)).eval z' =
          max ((ψ (cfPointInf Γ₁ p)).eval z') ((-l : ℝ) : EReal) := fun z' ↦ by
      rw [cfPoint_eq_cfPointInf_add_ofReal Γ₁ p l hl, map_add ψ, AlgHom.commutes ψ,
        Rat.eval_add, Rat.eval_algebraMap_ofReal]
    refine ⟨fun x' ↦ ?_, fun x' ⟨hgt, hlt⟩ ↦ ?_⟩
    · rw [heval x']
      refine ⟨le_max_right _ _, max_le ?_ ?_⟩
      · have h1 : (ψ (cfPointInf Γ₁ p)).eval x' ≤ sSup (Set.range (ψ (cfPointInf Γ₁ p)).eval) :=
          le_csSup (OrderTop.bddAbove _) (Set.mem_range_self x')
        rwa [hsup0] at h1
      · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
        linarith
    · rw [heval x'] at hgt hlt
      have hgt' : ((-l : ℝ) : EReal) < (ψ (cfPointInf Γ₁ p)).eval x' := by
        rcases le_total ((ψ (cfPointInf Γ₁ p)).eval x') ((-l : ℝ) : EReal) with h1 | h2
        · rw [max_eq_right h1] at hgt
          exact absurd hgt (lt_irrefl _)
        · rwa [max_eq_left h2] at hgt
      have hlt' : (ψ (cfPointInf Γ₁ p)).eval x' < 0 := (le_max_left _ _).trans_lt hlt
      have hgtε : ((-ε : ℝ) : EReal) < (ψ (cfPointInf Γ₁ p)).eval x' :=
        lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith)) hgt'
      cases x' with
      | infty r =>
        rw [hg, Rat.eval_some, NonzeroRat.eval_infty] at hgtε hlt'
        split_ifs at hgtε hlt' with hpos hneg
        · exact absurd hlt' (not_lt_of_ge le_top)
        · exact absurd hgtε (not_lt_of_ge bot_le)
        · have hk0 : g'.rayTerminalSlope r = 0 := by omega
          rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt'
          rw [EReal.coe_lt_coe_iff] at hgtε
          exact absurd ⟨hgtε, hlt'⟩ (hR0 r hk0)
      | finite q =>
        rw [hg, Rat.eval_some, NonzeroRat.eval_finite, ← EReal.coe_zero,
          EReal.coe_lt_coe_iff] at hlt'
        rw [hg, Rat.eval_some, NonzeroRat.eval_finite, EReal.coe_lt_coe_iff] at hgtε
        rw [hg, Rat.eval_some, NonzeroRat.eval_finite, EReal.coe_lt_coe_iff] at hgt'
        cases q with
        | vertex v => exact absurd ⟨hgtε, hlt'⟩ (hV v)
        | edge e t₀ =>
          obtain ⟨S, hSsub, hS, hnoS⟩ := hE e
          have hno0 : ¬ (-ε < g'.toFun (Γ₂.graph.edgeMap e 0) ∧
              g'.toFun (Γ₂.graph.edgeMap e 0) < 0) := by
            rw [Γ₂.graph.edgeMap_zero]; exact hV (Γ₂.graph.src e)
          rw [← Γ₂.graph.edgeMap_coe_Ioo e t₀] at hgtε hlt' hgt'
          obtain ⟨u, v, m, c, hu0, hut₀, ht₀v, hvL, hmne, hmc⟩ :=
            exists_affine_nonzero_slope_of_no_crit_Icc (P := fun y ↦ -ε < y ∧ y < 0)
              (g'.piecewiseIntegralAffine.2.1 e) hSsub hS hno0 hnoS t₀.2 ⟨hgtε, hlt'⟩
          have h1 : -l < (m : ℝ) * t₀.1 + c := by
            rw [← hmc t₀.1 ⟨hut₀.le, ht₀v.le⟩]; exact hgt'
          let gap : ℝ := ((m : ℝ) * t₀.1 + c) - (-l)
          have hgap : 0 < gap := by dsimp [gap]; linarith
          have habsm : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hmne)
          let δ : ℝ := min ((t₀.1 - u) / 2) (min ((v - t₀.1) / 2) (gap / (2 * |(m : ℝ)|)))
          have hδ : 0 < δ := lt_min (half_pos (by linarith))
            (lt_min (half_pos (by linarith)) (div_pos hgap (by positivity)))
          have hδu : u ≤ t₀.1 - δ := by
            have : δ ≤ (t₀.1 - u) / 2 := min_le_left _ _
            linarith
          have hδv : t₀.1 + δ ≤ v := by
            have : δ ≤ (v - t₀.1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
            linarith
          have hδgap : δ ≤ gap / (2 * |(m : ℝ)|) :=
            (min_le_right _ _).trans (min_le_right _ _)
          refine Or.inl ⟨e, t₀, rfl, t₀.1 - δ, t₀.1 + δ, m, c,
            hu0.trans hδu, by linarith, by linarith, hδv.trans hvL, hmne, fun t ht ↦ ?_⟩
          have ht_uv : t ∈ Set.Icc u v := ⟨hδu.trans ht.1, ht.2.trans hδv⟩
          have hsub_t : -l < (m : ℝ) * t + c := by
            have habs_dt : |t - t₀.1| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have hprod : |(m : ℝ) * (t - t₀.1)| ≤ gap / 2 := by
              rw [abs_mul]
              calc |(m : ℝ)| * |t - t₀.1| ≤ |(m : ℝ)| * δ :=
                    mul_le_mul_of_nonneg_left habs_dt habsm.le
                _ ≤ |(m : ℝ)| * (gap / (2 * |(m : ℝ)|)) :=
                    mul_le_mul_of_nonneg_left hδgap habsm.le
                _ = gap / 2 := by field_simp [habsm.ne']
            have hneg_abs : -|(m : ℝ) * (t - t₀.1)| ≤ (m : ℝ) * (t - t₀.1) := neg_abs_le _
            dsimp [gap] at hprod
            linarith
          rw [heval (.finite (Γ₂.graph.edgeMap e t)), hg, Rat.eval_some, NonzeroRat.eval_finite,
            hmc t ht_uv, max_eq_left]
          rw [EReal.coe_le_coe_iff]
          linarith
        | ray r t₀ =>
          obtain ⟨R, S, hR0', hSsub, hS, htail, hnoR, hnoS⟩ := hR r
          have hno0 : ¬ (-ε < g'.toFun (Γ₂.graph.rayMap r 0) ∧
              g'.toFun (Γ₂.graph.rayMap r 0) < 0) := by
            rw [Γ₂.graph.rayMap_zero]; exact hV (Γ₂.graph.rayOrigin r)
          rw [← Γ₂.graph.rayMap_coe_Ioi r t₀] at hgtε hlt' hgt'
          obtain ⟨u, v, m, c, hu0, hut₀, ht₀v, hmne, hmc⟩ :=
            exists_affine_nonzero_slope_of_no_crit_Ici (P := fun y ↦ -ε < y ∧ y < 0) hR0'
              (g'.piecewiseIntegralAffine.1.2 r) (g'.piecewiseIntegralAffine.2.2 r)
              hSsub hS htail hno0 hnoR hnoS t₀.2 ⟨hgtε, hlt'⟩
          have h1 : -l < (m : ℝ) * t₀.1 + c := by
            rw [← hmc t₀.1 ⟨hut₀.le, ht₀v.le⟩]; exact hgt'
          let gap : ℝ := ((m : ℝ) * t₀.1 + c) - (-l)
          have hgap : 0 < gap := by dsimp [gap]; linarith
          have habsm : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hmne)
          let δ : ℝ := min ((t₀.1 - u) / 2) (min ((v - t₀.1) / 2) (gap / (2 * |(m : ℝ)|)))
          have hδ : 0 < δ := lt_min (half_pos (by linarith))
            (lt_min (half_pos (by linarith)) (div_pos hgap (by positivity)))
          have hδu : u ≤ t₀.1 - δ := by
            have : δ ≤ (t₀.1 - u) / 2 := min_le_left _ _
            linarith
          have hδv : t₀.1 + δ ≤ v := by
            have : δ ≤ (v - t₀.1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
            linarith
          have hδgap : δ ≤ gap / (2 * |(m : ℝ)|) :=
            (min_le_right _ _).trans (min_le_right _ _)
          refine Or.inr ⟨r, t₀, rfl, t₀.1 - δ, t₀.1 + δ, m, c,
            hu0.trans hδu, by linarith, by linarith, hmne, fun t ht ↦ ?_⟩
          have ht_uv : t ∈ Set.Icc u v := ⟨hδu.trans ht.1, ht.2.trans hδv⟩
          have hsub_t : -l < (m : ℝ) * t + c := by
            have habs_dt : |t - t₀.1| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have hprod : |(m : ℝ) * (t - t₀.1)| ≤ gap / 2 := by
              rw [abs_mul]
              calc |(m : ℝ)| * |t - t₀.1| ≤ |(m : ℝ)| * δ :=
                    mul_le_mul_of_nonneg_left habs_dt habsm.le
                _ ≤ |(m : ℝ)| * (gap / (2 * |(m : ℝ)|)) :=
                    mul_le_mul_of_nonneg_left hδgap habsm.le
                _ = gap / 2 := by field_simp [habsm.ne']
            have hneg_abs : -|(m : ℝ) * (t - t₀.1)| ≤ (m : ℝ) * (t - t₀.1) := neg_abs_le _
            dsimp [gap] at hprod
            linarith
          rw [heval (.finite (Γ₂.graph.rayMap r t)), hg, Rat.eval_some, NonzeroRat.eval_finite,
            hmc t ht_uv, max_eq_left]
          rw [EReal.coe_le_coe_iff]
          linarith

private lemma exists_lower_sublevel_without_critical (h' : NonzeroRat Γ) :
    ∃ M > 0,
      (∀ v : Γ.V, ¬ (h'.toFun (.vertex v) < -M)) ∧
      (∀ r : Γ.Ray, h'.rayTerminalSlope r = 0 →
        ¬ (h'.rayTerminalIntercept r < -M)) ∧
      (∀ e : Γ.BEdge, ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Set.Ioo 0 (Γ.graph.edgeLen e) ∧
        (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ Γ.graph.edgeLen e →
          Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
          ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, h'.toFun (Γ.graph.edgeMap e t) = m * t + c) ∧
        (∀ s ∈ S, ¬ (h'.toFun (Γ.graph.edgeMap e s) < -M))) ∧
      (∀ r : Γ.Ray, ∃ (R : ℝ) (S : Finset ℝ), 0 ≤ R ∧ (↑S : Set ℝ) ⊆ Set.Ioo 0 R ∧
        (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ R → Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
          ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, h'.toFun (Γ.graph.rayMap r t) = m * t + c) ∧
        (∀ t ≥ R, h'.toFun (Γ.graph.rayMap r t) =
          (h'.rayTerminalSlope r : ℝ) * t + h'.rayTerminalIntercept r) ∧
        ¬ (h'.toFun (Γ.graph.rayMap r R) < -M) ∧
        (∀ s ∈ S, ¬ (h'.toFun (Γ.graph.rayMap r s) < -M))) := by
  classical
  have hE_data : ∀ e : Γ.BEdge, ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Set.Ioo 0 (Γ.graph.edgeLen e) ∧
      ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ Γ.graph.edgeLen e →
        Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
        ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, h'.toFun (Γ.graph.edgeMap e t) = m * t + c :=
    fun e ↦ (h'.piecewiseIntegralAffine.1.1 e).2
  have hR_data : ∀ r : Γ.Ray, ∃ (R : ℝ) (S : Finset ℝ), 0 ≤ R ∧ (↑S : Set ℝ) ⊆ Set.Ioo 0 R ∧
      (∀ u v : ℝ, 0 ≤ u → u < v → v ≤ R → Disjoint (↑S : Set ℝ) (Set.Ioo u v) →
        ∃ m c : ℝ, ∀ t ∈ Set.Icc u v, h'.toFun (Γ.graph.rayMap r t) = m * t + c) ∧
      (∀ t ≥ R, h'.toFun (Γ.graph.rayMap r t) =
        (h'.rayTerminalSlope r : ℝ) * t + h'.rayTerminalIntercept r) := by
    intro r
    obtain ⟨R₁, hR₁, hPA, k, b, htail₁⟩ := h'.piecewiseIntegralAffine.1.2 r
    obtain ⟨R₂, _, htail₂⟩ := h'.eventually_eq_rayTerminal r
    let T := max R₁ R₂
    have hT1 := (htail₁ T (le_max_left R₁ R₂)).symm.trans (htail₂ T (le_max_right R₁ R₂))
    have hT2 := (htail₁ (T + 1) (by dsimp [T]; linarith [le_max_left R₁ R₂])).symm.trans
      (htail₂ (T + 1) (by dsimp [T]; linarith [le_max_right R₁ R₂]))
    have hk : k = (h'.rayTerminalSlope r : ℝ) := by linarith
    have hb : b = h'.rayTerminalIntercept r := by rw [hk] at hT1; linarith
    refine ⟨R₁, hPA.2.choose, hR₁, hPA.2.choose_spec.1, hPA.2.choose_spec.2, fun t ht ↦ ?_⟩
    have h := htail₁ t ht
    dsimp only at h
    rw [h, hk, hb]
  let valsV : Finset ℝ := Finset.univ.image (fun v : Γ.V ↦ h'.toFun (.vertex v))
  let valsR0 : Finset ℝ :=
    (Finset.univ.filter (fun r : Γ.Ray ↦ h'.rayTerminalSlope r = 0)).image
      (fun r : Γ.Ray ↦ h'.rayTerminalIntercept r)
  let valsE : Finset ℝ :=
    Finset.univ.biUnion fun e : Γ.BEdge ↦
      (hE_data e).choose.image (fun s ↦ h'.toFun (Γ.graph.edgeMap e s))
  let valsR : Finset ℝ :=
    Finset.univ.biUnion fun r : Γ.Ray ↦
      insert (h'.toFun (Γ.graph.rayMap r (hR_data r).choose))
        ((hR_data r).choose_spec.choose.image (fun s ↦ h'.toFun (Γ.graph.rayMap r s)))
  let negAll : Finset ℝ := insert 0 ((valsV ∪ valsR0 ∪ valsE ∪ valsR).image (fun x ↦ -x))
  have hne : negAll.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let M : ℝ := negAll.max' hne + 1
  have hM : 0 < M := by
    have h0 : 0 ≤ negAll.max' hne := negAll.le_max' 0 (Finset.mem_insert_self _ _)
    dsimp [M]; linarith
  have hnot_crit : ∀ x ∈ valsV ∪ valsR0 ∪ valsE ∪ valsR, ¬ (x < -M) := by
    intro x hx hlt
    have hmem : -x ∈ negAll :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hle : -x ≤ negAll.max' hne := negAll.le_max' (-x) hmem
    dsimp [M] at hlt; linarith
  refine ⟨M, hM, ?_, ?_, ?_, ?_⟩
  · intro v
    exact hnot_crit _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))))
  · intro r hr0
    exact hnot_crit _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0⟩, rfl⟩))))
  · intro e
    refine ⟨(hE_data e).choose, (hE_data e).choose_spec.1, (hE_data e).choose_spec.2,
      fun s hs ↦ ?_⟩
    exact hnot_crit _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, Finset.mem_image_of_mem _ hs⟩)))
  · intro r
    refine ⟨(hR_data r).choose, (hR_data r).choose_spec.choose,
      (hR_data r).choose_spec.choose_spec.1, (hR_data r).choose_spec.choose_spec.2.1,
      (hR_data r).choose_spec.choose_spec.2.2.1, (hR_data r).choose_spec.choose_spec.2.2.2,
      ?_, fun s hs ↦ ?_⟩
    · exact hnot_crit _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_insert_self _ _⟩))
    · exact hnot_crit _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs)⟩))

/-- Claim 3.8: For any point at infinity $x = \infty_r \in \Gamma_{1\infty}$,
there exists $t_0 > 0$ such that for all $t_1 \ge t_0$,
$H_{t_1} := \psi(\mathrm{CF}(\Gamma_1 \setminus (y_1, x], \infty))^{\odot(-1)}$
takes values in $[0, \infty]$, equals $\infty$ precisely on $\mathrm{Max}'_x$, and is locally
affine with nonzero integer slope at every point of $\{x' \mid 0 < H_{t_1}(x') < \infty\}$. -/
theorem exists_cfRayComplement_affine_level {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (r : Γ₁.Ray) :
    ∃ t₀ > 0,
      ∀ (t₁ : ℝ) (ht₁ : 0 < t₁), t₀ ≤ t₁ →
        (∀ x' : Γ₂.ExtPoint,
          0 ≤ (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval x') ∧
        (∀ x' : Γ₂.ExtPoint,
          0 < (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval x' ∧
            (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval x' < ⊤ →
          IsLocallyAffineNonzeroSlope (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹) x') := by
  have hne0 : ψ (cfRayComplement Γ₁ r 1 zero_lt_one) ≠ 0 := by
    intro h0
    exact cfRayComplement_ne_zero Γ₁ r 1 zero_lt_one (hψ (h0.trans (map_zero ψ).symm))
  rcases hh : ψ (cfRayComplement Γ₁ r 1 zero_lt_one) with ⟨_ | h'⟩
  · exact absurd hh hne0
  · obtain ⟨M, hM, hV, hR0, hE, hR⟩ := exists_lower_sublevel_without_critical h'
    let t₀ : ℝ := 1 + M
    have ht₀ : 0 < t₀ := by dsimp [t₀]; linarith
    refine ⟨t₀, ht₀, fun t₁ ht₁ hle ↦ ?_⟩
    have hrel := congrArg ψ
      (cfRayComplement_inv_relation Γ₁ r zero_lt_one (by dsimp [t₀] at hle; linarith))
    rw [map_add ψ, map_one ψ, Algebra.smul_def, map_mul ψ, AlgHom.commutes ψ,
      ← Algebra.smul_def] at hrel
    have heval : ∀ z' : Γ₂.ExtPoint,
        (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval z' =
          max (((-(t₁ - 1) : ℝ) : EReal) +
            (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)⁻¹).eval z') 0 := by
      intro z'
      have h1 := congrArg (fun f : Rat Γ₂ ↦ f.eval z') hrel
      rw [Rat.eval_add, Rat.eval_smul_ofReal, Rat.eval_one] at h1
      exact h1.symm
    refine ⟨fun x' ↦ by rw [heval x']; exact le_max_right _ _, fun x' ⟨hgt, hlt⟩ ↦ ?_⟩
    rw [heval x'] at hgt hlt
    have hgt' : ((t₁ - 1 : ℝ) : EReal) < (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)⁻¹).eval x' := by
      rcases le_total (((-(t₁ - 1) : ℝ) : EReal) +
          (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)⁻¹).eval x') 0 with h1 | h2
      · rw [max_eq_right h1] at hgt; exact absurd hgt (lt_irrefl _)
      · rw [max_eq_left h2] at hgt
        cases hv : (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)⁻¹).eval x' with
        | bot => rw [hv] at hgt; cases hgt
        | top => exact EReal.coe_lt_top _
        | coe c =>
          rw [hv, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hgt
          rw [EReal.coe_lt_coe_iff]; linarith
    have hlt' : (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)⁻¹).eval x' < ⊤ := by
      rcases le_total (((-(t₁ - 1) : ℝ) : EReal) +
          (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)⁻¹).eval x') 0 with h1 | h2
      · rw [max_eq_right h1] at hgt; exact absurd hgt (lt_irrefl _)
      · rw [max_eq_left h2] at hlt
        cases hv : (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)⁻¹).eval x' with
        | bot => exact bot_lt_top
        | coe c => exact EReal.coe_lt_top c
        | top => rw [hv, EReal.coe_add_top] at hlt; exact absurd hlt (lt_irrefl _)
    have hgt_orig :
        (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)).eval x' < ((-(t₁ - 1) : ℝ) : EReal) := by
      rw [map_inv₀ ψ, Rat.eval_inv _ _ hne0] at hgt'
      cases hv : (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)).eval x' with
      | bot => exact EReal.bot_lt_coe _
      | top => rw [hv] at hgt'; cases hgt'
      | coe c =>
        rw [hv, ← EReal.coe_neg, EReal.coe_lt_coe_iff] at hgt'
        rw [EReal.coe_lt_coe_iff]; linarith
    have hlt_orig : ⊥ < (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)).eval x' := by
      rw [map_inv₀ ψ, Rat.eval_inv _ _ hne0] at hlt'
      cases hv : (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)).eval x' with
      | bot => rw [hv] at hlt'; exact absurd hlt' (lt_irrefl _)
      | coe c => exact EReal.bot_lt_coe c
      | top => exact bot_lt_top
    have hltM_orig : (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)).eval x' < ((-M : ℝ) : EReal) := by
      refine hgt_orig.trans_le ?_
      rw [EReal.coe_le_coe_iff]
      dsimp [t₀] at hle; linarith
    cases x' with
    | infty r' =>
      rw [hh, Rat.eval_some, NonzeroRat.eval_infty] at hltM_orig hlt_orig
      split_ifs at hltM_orig hlt_orig with hpos hneg
      · exact absurd hltM_orig (not_lt_of_ge le_top)
      · exact absurd hlt_orig (not_lt_of_ge bot_le)
      · have hk0 : h'.rayTerminalSlope r' = 0 := by omega
        rw [EReal.coe_lt_coe_iff] at hltM_orig
        exact absurd hltM_orig (hR0 r' hk0)
    | finite q =>
      rw [hh, Rat.eval_some, NonzeroRat.eval_finite, EReal.coe_lt_coe_iff] at hltM_orig hgt_orig
      cases q with
      | vertex v => exact absurd hltM_orig (hV v)
      | edge e t_e =>
        obtain ⟨S, hSsub, hS, hnoS⟩ := hE e
        have hno0 : ¬ (h'.toFun (Γ₂.graph.edgeMap e 0) < -M) := by
          rw [Γ₂.graph.edgeMap_zero]; exact hV (Γ₂.graph.src e)
        rw [← Γ₂.graph.edgeMap_coe_Ioo e t_e] at hltM_orig hgt_orig
        obtain ⟨u, v, m, c, hu0, hut₀, ht₀v, hvL, hmne, hmc⟩ :=
          exists_affine_nonzero_slope_of_no_crit_Icc (P := fun y ↦ y < -M)
            (h'.piecewiseIntegralAffine.2.1 e) hSsub hS hno0 hnoS t_e.2 hltM_orig
        have h1 : (m : ℝ) * t_e.1 + c < -(t₁ - 1) := by
          rw [← hmc t_e.1 ⟨hut₀.le, ht₀v.le⟩]; exact hgt_orig
        let gap : ℝ := -(t₁ - 1) - ((m : ℝ) * t_e.1 + c)
        have hgap : 0 < gap := by dsimp [gap]; linarith
        have habsm : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hmne)
        let δ : ℝ := min ((t_e.1 - u) / 2) (min ((v - t_e.1) / 2) (gap / (2 * |(m : ℝ)|)))
        have hδ : 0 < δ := lt_min (half_pos (by linarith))
          (lt_min (half_pos (by linarith)) (div_pos hgap (by positivity)))
        have hδu : u ≤ t_e.1 - δ := by
          have : δ ≤ (t_e.1 - u) / 2 := min_le_left _ _
          linarith
        have hδv : t_e.1 + δ ≤ v := by
          have : δ ≤ (v - t_e.1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith
        have hδgap : δ ≤ gap / (2 * |(m : ℝ)|) :=
          (min_le_right _ _).trans (min_le_right _ _)
        refine Or.inl ⟨e, t_e, rfl, t_e.1 - δ, t_e.1 + δ, -m, -(t₁ - 1) - c,
          hu0.trans hδu, by linarith, by linarith, hδv.trans hvL,
          neg_ne_zero.mpr hmne, fun t ht ↦ ?_⟩
        have ht_uv : t ∈ Set.Icc u v := ⟨hδu.trans ht.1, ht.2.trans hδv⟩
        have hsub_t : (m : ℝ) * t + c < -(t₁ - 1) := by
          have habs_dt : |t - t_e.1| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hprod : |(m : ℝ) * (t - t_e.1)| ≤ gap / 2 := by
            rw [abs_mul]
            calc |(m : ℝ)| * |t - t_e.1| ≤ |(m : ℝ)| * δ :=
                  mul_le_mul_of_nonneg_left habs_dt habsm.le
              _ ≤ |(m : ℝ)| * (gap / (2 * |(m : ℝ)|)) :=
                  mul_le_mul_of_nonneg_left hδgap habsm.le
              _ = gap / 2 := by field_simp [habsm.ne']
          have hle_abs : (m : ℝ) * (t - t_e.1) ≤ |(m : ℝ) * (t - t_e.1)| := le_abs_self _
          dsimp [gap] at hprod
          linarith
        rw [heval (.finite (Γ₂.graph.edgeMap e t)), map_inv₀ ψ, Rat.eval_inv _ _ hne0,
          hh, Rat.eval_some, NonzeroRat.eval_finite, hmc t ht_uv, ← EReal.coe_neg, ← EReal.coe_add,
          max_eq_left]
        · rw [EReal.coe_eq_coe_iff]; push_cast; ring
        · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
          linarith
      | ray r' t_r =>
        obtain ⟨R, S, hR0', hSsub, hS, htail, hnoR, hnoS⟩ := hR r'
        have hno0 : ¬ (h'.toFun (Γ₂.graph.rayMap r' 0) < -M) := by
          rw [Γ₂.graph.rayMap_zero]; exact hV (Γ₂.graph.rayOrigin r')
        rw [← Γ₂.graph.rayMap_coe_Ioi r' t_r] at hltM_orig hgt_orig
        obtain ⟨u, v, m, c, hu0, hut₀, ht₀v, hmne, hmc⟩ :=
          exists_affine_nonzero_slope_of_no_crit_Ici (P := fun y ↦ y < -M) hR0'
            (h'.piecewiseIntegralAffine.1.2 r') (h'.piecewiseIntegralAffine.2.2 r')
            hSsub hS htail hno0 hnoR hnoS t_r.2 hltM_orig
        have h1 : (m : ℝ) * t_r.1 + c < -(t₁ - 1) := by
          rw [← hmc t_r.1 ⟨hut₀.le, ht₀v.le⟩]; exact hgt_orig
        let gap : ℝ := -(t₁ - 1) - ((m : ℝ) * t_r.1 + c)
        have hgap : 0 < gap := by dsimp [gap]; linarith
        have habsm : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hmne)
        let δ : ℝ := min ((t_r.1 - u) / 2) (min ((v - t_r.1) / 2) (gap / (2 * |(m : ℝ)|)))
        have hδ : 0 < δ := lt_min (half_pos (by linarith))
          (lt_min (half_pos (by linarith)) (div_pos hgap (by positivity)))
        have hδu : u ≤ t_r.1 - δ := by
          have : δ ≤ (t_r.1 - u) / 2 := min_le_left _ _
          linarith
        have hδv : t_r.1 + δ ≤ v := by
          have : δ ≤ (v - t_r.1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith
        have hδgap : δ ≤ gap / (2 * |(m : ℝ)|) :=
          (min_le_right _ _).trans (min_le_right _ _)
        refine Or.inr ⟨r', t_r, rfl, t_r.1 - δ, t_r.1 + δ, -m, -(t₁ - 1) - c,
          hu0.trans hδu, by linarith, by linarith, neg_ne_zero.mpr hmne, fun t ht ↦ ?_⟩
        have ht_uv : t ∈ Set.Icc u v := ⟨hδu.trans ht.1, ht.2.trans hδv⟩
        have hsub_t : (m : ℝ) * t + c < -(t₁ - 1) := by
          have habs_dt : |t - t_r.1| ≤ δ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have hprod : |(m : ℝ) * (t - t_r.1)| ≤ gap / 2 := by
            rw [abs_mul]
            calc |(m : ℝ)| * |t - t_r.1| ≤ |(m : ℝ)| * δ :=
                  mul_le_mul_of_nonneg_left habs_dt habsm.le
              _ ≤ |(m : ℝ)| * (gap / (2 * |(m : ℝ)|)) :=
                  mul_le_mul_of_nonneg_left hδgap habsm.le
              _ = gap / 2 := by field_simp [habsm.ne']
          have hle_abs : (m : ℝ) * (t - t_r.1) ≤ |(m : ℝ) * (t - t_r.1)| := le_abs_self _
          dsimp [gap] at hprod
          linarith
        rw [heval (.finite (Γ₂.graph.rayMap r' t)), map_inv₀ ψ, Rat.eval_inv _ _ hne0,
          hh, Rat.eval_some, NonzeroRat.eval_finite, hmc t ht_uv, ← EReal.coe_neg, ← EReal.coe_add,
          max_eq_left]
        · rw [EReal.coe_eq_coe_iff]; push_cast; ring
        · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
          linarith

end SublevelStructure

end Papers.arxiv_2304_03508
