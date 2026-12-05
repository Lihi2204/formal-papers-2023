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

public import Papers.arxiv_2304_03508.MorphismStructure

/-!
# Pullback Agreement on Chip-Firing Generators and Subdivision Affine Bounds

This module establishes agreement between an injective $\boldsymbol{T}$-algebra homomorphism
$\psi : \mathrm{Rat}(\Gamma_1) \hookrightarrow \mathrm{Rat}(\Gamma_2)$ and the pullback
$\varphi^*$ along its induced tropical curve morphism $\varphi : \Gamma_2 \to \Gamma_1$ on
chip-firing generators, together with finite evaluation identities and edge-level affine and
Lipschitz bounds on subdivisions.

## Main declarations

- `eval_psi_cfPointInf`: Pointwise agreement of $\psi$ and $\varphi^*$ on infinite-level point
  chip-firing moves $\mathrm{CF}(\{p\}, \infty)$.
- `pullback_constructedMorphism_cfPointInf`: Equality $\varphi^*(\mathrm{CF}(\{p\}, \infty)) =
  \psi(\mathrm{CF}(\{p\}, \infty))$.
- `pullback_constructedMorphism_cfPoint`: Equality $\varphi^*(\mathrm{CF}(\{p\}, l)) =
  \psi(\mathrm{CF}(\{p\}, l))$.
- `pullback_constructedMorphism_cfRayComplement`: Equality of $\varphi^*$ and $\psi$ on
  ray-complement chip-firing moves at admissible levels.
- `rat_eval_zpow_finite`, `rat_eval_prod_finite`, `rat_eval_sum_finite`: Finite-point evaluation
  identities for integer powers, finite products, and finite sums in $\mathrm{Rat}(\Gamma)$.
- `affine_on_subdivision_edge`: Integral-slope affine representation of a nonzero rational
  function on an edge of a subdivision containing all breakpoints.
- `vertex_lip_bound_of_edge_affine`: Global Lipschitz bound between vertices from bounded
  integral edge slopes and constant rays.

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `\label{cl8}`: `pullback_constructedMorphism_cfRayComplement`.
  - `\label{lemma9}` and `\label{cor5}`: `pullback_constructedMorphism_cfPointInf`,
    `pullback_constructedMorphism_cfPoint`, `affine_on_subdivision_edge`,
    `vertex_lip_bound_of_edge_affine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter

universe u v

/-! ### 1. Pullback Agreement on Chip-Firing Generators -/

section PullbackAgreement

variable {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}

/-- Agreement of $\psi$ and $\varphi^*$ on infinite-level point chip-firing moves
$\mathrm{CF}(\{p\}, \infty)$ at every point of $\Gamma_2$. -/
lemma eval_psi_cfPointInf
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (p : Γ₁.graph.Point) (x' : Γ₂.ExtPoint) :
    (ψ (cfPointInf Γ₁ p)).eval x' = (cfPointInf Γ₁ p).eval (constructedFun ψ hψ x') := by
  have hm := mem_maxPrime_constructedFun ψ hψ x'
  cases hy : constructedFun ψ hψ x' with
  | finite y =>
    rw [hy, maxPrime_finite] at hm
    rw [eval_cfPointInf_finite]
    have hy0 : (ψ (cfPointInf Γ₁ y)).eval x' = 0 := (mem_maxPrimeFinite_iff).mp hm
    by_cases hpy : p = y
    · subst hpy
      rw [dist_self, neg_zero, EReal.coe_zero]
      exact hy0
    · let d : ℝ := dist p y
      have hd : 0 < d := dist_pos.mpr hpy
      have hid1 : cfPointInf Γ₁ p +
          (ofReal (-d) : TropicalSemifield) • cfPointInf Γ₁ y =
          cfPointInf Γ₁ p := by
        apply Rat.ext_of_finite_eval; intro z
        rw [Rat.eval_add_finite, Rat.eval_smul_ofReal,
          eval_cfPointInf_finite, eval_cfPointInf_finite, ← EReal.coe_add, max_eq_left]
        rw [EReal.coe_le_coe_iff]
        dsimp only [d]
        linarith [dist_triangle p y z]
      have he1 := congrArg (fun h : Rat Γ₂ ↦ h.eval x') (congrArg ψ hid1)
      rw [map_add ψ, map_smul ψ, Rat.eval_add, Rat.eval_smul_ofReal, hy0, add_zero] at he1
      have hge : ((-d : ℝ) : EReal) ≤ (ψ (cfPointInf Γ₁ p)).eval x' := by
        rw [← he1]; exact le_max_right _ _
      have hid2 : cfPoint Γ₁ y d hd +
          (ofReal (-d) : TropicalSemifield) • (cfPointInf Γ₁ p)⁻¹ =
          (ofReal (-d) : TropicalSemifield) • (cfPointInf Γ₁ p)⁻¹ := by
        apply Rat.ext_of_finite_eval; intro z
        rw [Rat.eval_add_finite, Rat.eval_smul_ofReal,
          cfPoint_eq_cfPointInf_add_ofReal Γ₁ y d hd, Rat.eval_add_finite,
          eval_cfPointInf_finite, Rat.eval_algebraMap_ofReal,
          Rat.eval_inv_finite _ _ (cfPointInf_ne_zero Γ₁ p), eval_cfPointInf_finite,
          ← EReal.coe_neg, neg_neg, ← EReal.coe_add, max_eq_right]
        refine max_le ?_ ?_
        · rw [EReal.coe_le_coe_iff]
          dsimp only [d]
          linarith [dist_triangle p z y, dist_comm y z]
        · rw [EReal.coe_le_coe_iff]
          linarith [dist_nonneg (x := p) (y := z)]
      have hcfy0 : (ψ (cfPoint Γ₁ y d hd)).eval x' = 0 := by
        rw [cfPoint_eq_cfPointInf_add_ofReal Γ₁ y d hd, map_add ψ, AlgHom.commutes ψ,
          Rat.eval_add, hy0, Rat.eval_algebraMap_ofReal, max_eq_left]
        rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
        linarith
      have he2 := congrArg (fun h : Rat Γ₂ ↦ h.eval x') (congrArg ψ hid2)
      rw [map_add ψ, map_smul ψ, Rat.eval_add, Rat.eval_smul_ofReal, hcfy0] at he2
      have h0_le : (0 : EReal) ≤
          ((-d : ℝ) : EReal) + (ψ (cfPointInf Γ₁ p)⁻¹).eval x' := by
        rw [← he2]; exact le_max_left _ _
      have hpsi_ne : ψ (cfPointInf Γ₁ p) ≠ 0 := fun h0 ↦
        cfPointInf_ne_zero Γ₁ p (hψ (h0.trans (map_zero ψ).symm))
      have hinv := Rat.eval_inv (ψ (cfPointInf Γ₁ p)) x' hpsi_ne
      rw [← map_inv₀ ψ] at hinv
      rw [hinv] at h0_le
      have hle : (ψ (cfPointInf Γ₁ p)).eval x' ≤ ((-d : ℝ) : EReal) := by
        cases hv : (ψ (cfPointInf Γ₁ p)).eval x' with
        | bot => exact bot_le
        | top =>
          rw [hv] at h0_le
          change (0 : EReal) ≤ ((-d : ℝ) : EReal) + ⊥ at h0_le
          rw [EReal.add_bot] at h0_le
          cases h0_le
        | coe c =>
          rw [hv, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_zero,
            EReal.coe_le_coe_iff] at h0_le
          rw [EReal.coe_le_coe_iff]; linarith
      exact le_antisymm hle hge
  | infty r =>
    rw [hy, maxPrime_infty] at hm
    rw [eval_cfPointInf_infty]
    have hrc_bot : (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)).eval x' = ⊥ := by
      have htop : (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)⁻¹).eval x' = ⊤ :=
        (mem_maxPrimeInfty_iff ψ r 1 zero_lt_one x').mpr hm
      have hinv := Rat.eval_inv (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)) x'
        (fun h0 ↦ cfRayComplement_ne_zero Γ₁ r 1 zero_lt_one (hψ (h0.trans (map_zero ψ).symm)))
      rw [← map_inv₀ ψ] at hinv
      rw [htop] at hinv
      cases hv : (ψ (cfRayComplement Γ₁ r 1 zero_lt_one)).eval x' with
      | bot => rfl
      | top => rw [hv] at hinv; cases hinv
      | coe c => rw [hv] at hinv; cases hinv
    let C₀ : ℝ := dist p (.vertex (Γ₁.graph.rayOrigin r)) + 1
    have hid : cfPointInf Γ₁ p +
        (ofReal C₀ : TropicalSemifield) • cfRayComplement Γ₁ r 1 zero_lt_one =
        (ofReal C₀ : TropicalSemifield) • cfRayComplement Γ₁ r 1 zero_lt_one := by
      apply Rat.ext_of_finite_eval; intro z
      rw [Rat.eval_add_finite, Rat.eval_smul_ofReal, eval_cfPointInf_finite, max_eq_right]
      cases z with
      | vertex w =>
        rw [eval_cfRayComplement_vertex, ← EReal.coe_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
        dsimp only [C₀]
        linarith [dist_nonneg (x := p) (y := .vertex w),
          dist_nonneg (x := p) (y := .vertex (Γ₁.graph.rayOrigin r))]
      | edge e t =>
        rw [eval_cfRayComplement_edge, ← EReal.coe_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
        dsimp only [C₀]
        linarith [dist_nonneg (x := p) (y := .edge e t),
          dist_nonneg (x := p) (y := .vertex (Γ₁.graph.rayOrigin r))]
      | ray r' t =>
        by_cases hr' : r' = r
        · subst r'
          rw [← Γ₁.graph.rayMap_coe_Ioi r t,
            eval_cfRayComplement_rayMap_self Γ₁ r 1 zero_lt_one t.2.le,
            ← EReal.coe_add, EReal.coe_le_coe_iff]
          have htri := dist_triangle
            (.vertex (Γ₁.graph.rayOrigin r) : Γ₁.graph.Point) p (Γ₁.graph.rayMap r t.1)
          rw [dist_comm (.vertex (Γ₁.graph.rayOrigin r) : Γ₁.graph.Point) p] at htri
          have hray0 : dist (.vertex (Γ₁.graph.rayOrigin r) : Γ₁.graph.Point)
              (Γ₁.graph.rayMap r t.1) = t.1 := by
            rw [← Γ₁.graph.rayMap_zero r, Γ₁.graph.dist_rayMap_eq_abs_sub r le_rfl t.2.le,
              sub_zero, abs_of_pos t.2]
          dsimp only [C₀]
          rcases max_cases (0 : ℝ) (t.1 - 1) with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;>
            rw [hmax] <;>
            linarith [dist_nonneg (x := p) (y := .vertex (Γ₁.graph.rayOrigin r)),
              dist_nonneg (x := p) (y := Γ₁.graph.rayMap r t.1)]
        · rw [eval_cfRayComplement_ray_of_ne Γ₁ hr', ← EReal.coe_zero, ← EReal.coe_add,
            EReal.coe_le_coe_iff]
          dsimp only [C₀]
          linarith [dist_nonneg (x := p) (y := .ray r' t),
            dist_nonneg (x := p) (y := .vertex (Γ₁.graph.rayOrigin r))]
    have he := congrArg (fun h : Rat Γ₂ ↦ h.eval x') (congrArg ψ hid)
    rw [map_add ψ, map_smul ψ, Rat.eval_add, Rat.eval_smul_ofReal,
      hrc_bot, EReal.add_bot, max_eq_left bot_le] at he
    exact he

/-- Agreement of $\psi$ and $\varphi^*$ on every infinite-level point chip-firing move
$\mathrm{CF}(\{p\}, \infty)$ ($p \in \Gamma_1 \setminus \Gamma_{1\infty}$). -/
theorem pullback_constructedMorphism_cfPointInf
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (p : Γ₁.graph.Point) :
    (constructedMorphism ψ hψ).pullback (cfPointInf Γ₁ p) = ψ (cfPointInf Γ₁ p) := by
  apply Rat.ext_of_eval; intro x'
  rw [TropicalCurve.Morphism.eval_pullback, constructedMorphism_apply,
    eval_psi_cfPointInf ψ hψ p x']

/-- Agreement of $\psi$ and $\varphi^*$ on every finite-level point chip-firing move
$\mathrm{CF}(\{p\}, l)$ ($p \in \Gamma_1 \setminus \Gamma_{1\infty}$, $l > 0$). -/
theorem pullback_constructedMorphism_cfPoint
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (p : Γ₁.graph.Point) (l : ℝ) (hl : 0 < l) :
    (constructedMorphism ψ hψ).pullback (cfPoint Γ₁ p l hl) = ψ (cfPoint Γ₁ p l hl) := by
  apply Rat.ext_of_eval; intro x'
  rw [TropicalCurve.Morphism.eval_pullback, constructedMorphism_apply,
    cfPoint_eq_cfPointInf_add_ofReal Γ₁ p l hl, map_add ψ, AlgHom.commutes ψ,
    Rat.eval_add, Rat.eval_add, Rat.eval_algebraMap_ofReal, Rat.eval_algebraMap_ofReal,
    eval_psi_cfPointInf ψ hψ p x']

/-- Agreement of $\psi$ and $\varphi^*$ on ray-complement chip-firing moves
$\mathrm{CF}(\Gamma_1 \setminus (y, x], \infty)$ at admissible levels. -/
theorem pullback_constructedMorphism_cfRayComplement
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (r₀ : Γ₁.Ray) (t₁ : ℝ) (ht₁ : 0 < t₁)
    (hvalid : IsValidCfRayComplementLevel ψ r₀ t₁ ht₁) :
    (constructedMorphism ψ hψ).pullback (cfRayComplement Γ₁ r₀ t₁ ht₁) =
      ψ (cfRayComplement Γ₁ r₀ t₁ ht₁) := by
  suffices hinv : (constructedMorphism ψ hψ).pullback (cfRayComplement Γ₁ r₀ t₁ ht₁)⁻¹ =
      ψ (cfRayComplement Γ₁ r₀ t₁ ht₁)⁻¹ by
    have h1 := congrArg (·⁻¹) hinv
    rwa [← map_inv₀ (constructedMorphism ψ hψ).pullback, ← map_inv₀ ψ, inv_inv] at h1
  apply Rat.ext_of_eval; intro x'
  rw [TropicalCurve.Morphism.eval_pullback, constructedMorphism_apply]
  have hne : cfRayComplement Γ₁ r₀ t₁ ht₁ ≠ 0 := cfRayComplement_ne_zero Γ₁ r₀ t₁ ht₁
  let H := ψ (cfRayComplement Γ₁ r₀ t₁ ht₁)⁻¹
  have h0_le : 0 ≤ H.eval x' := hvalid.1 x'
  cases hv : H.eval x' with
  | bot => rw [hv] at h0_le; cases h0_le
  | top =>
    have hm : x' ∈ maxPrimeInfty ψ r₀ := (mem_maxPrimeInfty_iff ψ r₀ t₁ ht₁ x').mp hv
    rw [constructedFun_eq_of_mem_maxPrime ψ hψ (x := .infty r₀) (by rwa [maxPrime_infty]),
      Rat.eval_inv _ _ hne, eval_cfRayComplement_infty_self]
    rfl
  | coe c =>
    rw [hv, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0_le
    rcases eq_or_lt_of_le h0_le with rfl | hc_pos
    · have hnot_inf : constructedFun ψ hψ x' ≠ .infty r₀ := by
        intro hinf
        have hm := mem_maxPrime_constructedFun ψ hψ x'
        rw [hinf, maxPrime_infty] at hm
        have htop : H.eval x' = ⊤ := (mem_maxPrimeInfty_iff ψ r₀ t₁ ht₁ x').mpr hm
        rw [hv] at htop; cases htop
      cases hy : constructedFun ψ hψ x' with
      | infty r =>
        have hr : r ≠ r₀ := fun h ↦ hnot_inf (hy.trans (congrArg _ h))
        rw [Rat.eval_inv _ _ hne, eval_cfRayComplement_infty_of_ne Γ₁ hr t₁ ht₁,
          EReal.coe_zero, neg_zero]
      | finite q =>
        rw [Rat.eval_inv_finite _ _ hne]
        cases q with
        | vertex _ =>
          rw [eval_cfRayComplement_vertex, EReal.coe_zero, neg_zero]
        | edge _ _ =>
          rw [eval_cfRayComplement_edge, EReal.coe_zero, neg_zero]
        | ray r t =>
          by_cases hr : r = r₀
          · subst r
            rw [← Γ₁.graph.rayMap_coe_Ioi r₀ t,
              eval_cfRayComplement_rayMap_self Γ₁ r₀ t₁ ht₁ t.2.le]
            have hle_t1 : t.1 ≤ t₁ := by
              by_contra hgt; push Not at hgt
              have hm := mem_maxPrime_constructedFun ψ hψ x'
              rw [hy, maxPrime_finite, ← Γ₁.graph.rayMap_coe_Ioi r₀ t] at hm
              have hpos := mem_maxPrimeFinite_ray_subset ψ hψ r₀ t₁ ht₁ hvalid hgt hm
              simp only [Set.mem_ofPred_eq] at hpos
              change H.eval x' = ((t.1 - t₁ : ℝ) : EReal) at hpos
              rw [hv, EReal.coe_eq_coe_iff] at hpos
              linarith
            rw [max_eq_left (sub_nonpos.mpr hle_t1), neg_zero, EReal.coe_zero, neg_zero]
          · rw [eval_cfRayComplement_ray_of_ne Γ₁ hr, EReal.coe_zero, neg_zero]
    · let s := t₁ + c
      have hts : t₁ < s := by dsimp only [s]; linarith
      have hv' : H.eval x' = ((s - t₁ : ℝ) : EReal) := by
        rw [hv]; congr 1; dsimp only [s]; ring
      have hm := ray_subset_maxPrimeFinite ψ hψ r₀ t₁ ht₁ hvalid hts hv'
      rw [constructedFun_eq_of_mem_maxPrime ψ hψ (x := .finite (Γ₁.graph.rayMap r₀ s))
          (by rwa [maxPrime_finite]), Rat.eval_inv_finite _ _ hne,
        eval_cfRayComplement_rayMap_self Γ₁ r₀ t₁ ht₁ (ht₁.trans hts).le,
        max_eq_right (sub_nonneg.mpr hts.le), ← EReal.coe_neg, neg_neg]
      congr 1; dsimp only [s]; ring

/-! ### 2. Finite Evaluation Identities and Subdivision Affine/Lipschitz Bounds -/

/-- Evaluation of an integer power of a nonzero rational function at a finite point. -/
lemma rat_eval_zpow_finite {Γ : TropicalCurve.{u}} (f : Rat Γ) (hf : f ≠ 0)
    (n : ℤ) (p : Γ.graph.Point) :
    (f ^ n).eval (.finite p) = ((n : ℝ) : EReal) * f.eval (.finite p) := by
  have hnat : ∀ k : ℕ, (f ^ k).eval (.finite p) = ((k : ℝ) : EReal) * f.eval (.finite p) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Rat.eval_one, Nat.cast_zero, EReal.coe_zero, zero_mul]
    | succ k ih =>
      rw [pow_succ, Rat.eval_mul_finite, ih]
      rcases f with ⟨_ | g⟩
      · exact absurd rfl hf
      · simp only [Rat.eval_some, NonzeroRat.eval_finite]
        rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
        push_cast; ring
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast, hnat k]
  | negSucc k =>
    rw [zpow_negSucc, Rat.eval_inv_finite _ _ (pow_ne_zero _ hf), hnat (k + 1)]
    rcases f with ⟨_ | g⟩
    · exact absurd rfl hf
    · simp only [Rat.eval_some, NonzeroRat.eval_finite]
      rw [← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
      push_cast; ring

/-- Evaluation of a finite product of rational functions at a finite point. -/
lemma rat_eval_prod_finite {ι : Type*} (s : Finset ι) {Γ : TropicalCurve.{u}}
    (F : ι → Rat Γ) (p : Γ.graph.Point) :
    (∏ i ∈ s, F i).eval (.finite p) = ∑ i ∈ s, (F i).eval (.finite p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Rat.eval_mul_finite, ih]

/-- Evaluation of a finite tropical sum of rational functions at a finite point. -/
lemma rat_eval_sum_finite {ι : Type*} (s : Finset ι) {Γ : TropicalCurve.{u}}
    (F : ι → Rat Γ) (p : Γ.graph.Point) :
    (∑ i ∈ s, F i).eval (.finite p) = s.sup fun i ↦ (F i).eval (.finite p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert, Rat.eval_add_finite, ih]

/-- On any edge of a subdivision whose vertices contain all vertices of $\Gamma$ and all
breakpoints of a nonzero rational function $g$, the restriction of $g$ is affine with integral
slope. -/
lemma affine_on_subdivision_edge {Γ : TropicalCurve.{u}}
    (g : NonzeroRat Γ) (sub : Γ.Subdivision)
    (BP : Finset Γ.graph.Point)
    (hBP_sub : ∀ x ∈ BP, ∃ w : sub.model.V, sub.pointIso (.vertex w) = x)
    (hBP_V : ∀ v : Γ.V, (.vertex v : Γ.graph.Point) ∈ BP)
    (S_E : Γ.BEdge → Finset ℝ)
    (hS_E : ∀ e : Γ.BEdge,
      (∀ u ∈ S_E e, Γ.graph.edgeMap e u ∈ BP) ∧
      ∀ u v, 0 ≤ u → u < v → v ≤ Γ.graph.edgeLen e →
        Disjoint (↑(S_E e) : Set ℝ) (Set.Ioo u v) →
        ∃ m c, ∀ t ∈ Set.Icc u v, g.toFun (Γ.graph.edgeMap e t) = m * t + c)
    (S_R : Γ.Ray → Finset ℝ)
    (hS_R : ∀ r : Γ.Ray,
      (∀ u ∈ S_R r, Γ.graph.rayMap r u ∈ BP) ∧
      ∀ u v, 0 ≤ u → u < v →
        Disjoint (↑(S_R r) : Set ℝ) (Set.Ioo u v) →
        ∃ m c, ∀ t ∈ Set.Icc u v, g.toFun (Γ.graph.rayMap r t) = m * t + c)
    (e' : sub.model.BEdge) :
    ∃ k : ℤ, ∀ s ∈ Set.Icc 0 (sub.model.graph.edgeLen e'),
      g.toFun (sub.pointIso (sub.model.graph.edgeMap e' s)) =
        g.toFun (sub.pointIso (.vertex (sub.model.graph.src e'))) + (k : ℝ) * s := by
  classical
  let L' := sub.model.graph.edgeLen e'
  have hL' : 0 < L' := sub.model.graph.edgeLen_pos e'
  let γ : ℝ → Γ.graph.Point := fun s ↦ sub.pointIso (sub.model.graph.edgeMap e' s)
  have hγ_cont : ContinuousOn γ (Set.Icc 0 L') :=
    sub.pointIso.continuous.continuousOn.comp
      (sub.model.graph.continuous_edgeMap e').continuousOn (fun _ _ ↦ Set.mem_univ _)
  have hγ_no_BP : ∀ s ∈ Set.Ioo 0 L', γ s ∉ BP := by
    intro s hs hmem
    obtain ⟨w, hw⟩ := hBP_sub _ hmem
    have hinj := sub.pointIso.injective hw.symm
    rw [sub.model.graph.edgeMap_of_mem_Ioo e' hs] at hinj
    cases hinj
  have hγ_no_vert : ∀ s ∈ Set.Ioo 0 L', ∀ v : Γ.V, γ s ≠ .vertex v :=
    fun s hs v hv ↦ hγ_no_BP s hs (hv ▸ hBP_V v)
  rcases openEdgeSet_or_openRaySet_of_Ioo_no_vertex hL'
      (hγ_cont.mono Set.Ioo_subset_Icc_self) hγ_no_vert with ⟨e, h_all_e⟩ | ⟨r, h_all_r⟩
  · let L := Γ.graph.edgeLen e
    have hL : 0 < L := Γ.graph.edgeLen_pos e
    let c : ℝ → ℝ :=
      fun s ↦ if h : γ s ∈ Γ.graph.openEdgeSet e then (Classical.choose h).1 else 0
    have hc_mem : ∀ s ∈ Set.Ioo 0 L', c s ∈ Set.Ioo 0 L := fun s hs ↦ by
      have hm := h_all_e s hs
      dsimp only [c]
      rw [dite_eq_left_of_eq_true (eq_true hm)]
      exact (Classical.choose hm).2
    have hc_eq : ∀ s ∈ Set.Ioo 0 L', Γ.graph.edgeMap e (c s) = γ s := fun s hs ↦ by
      have hm := h_all_e s hs
      dsimp only [c]
      rw [dite_eq_left_of_eq_true (eq_true hm)]
      rw [Γ.graph.edgeMap_coe_Ioo e (Classical.choose hm)]
      exact Classical.choose_spec hm
    have h_iso_small : ∀ p ∈ Set.Ioo 0 L', ∀ q ∈ Set.Ioo 0 L',
        |q - p| ≤ min (L' / 2) (L / 4) → |c q - c p| = |q - p| := by
      intro p hp q hq hpq
      have hd : dist (γ p) (γ q) = |q - p| := by
        dsimp only [γ]; rw [sub.pointIso.dist_eq]
        exact sub.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e'
          ⟨hp.1.le, hp.2.le⟩ ⟨hq.1.le, hq.2.le⟩ (hpq.trans (min_le_left _ _))
      rw [← hc_eq p hp, ← hc_eq q hq] at hd
      have hmin := Γ.graph.min_abs_sub_le_dist_edgeMap e
        ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩ ⟨(hc_mem q hq).1.le, (hc_mem q hq).2.le⟩
      rw [hd] at hmin
      have hgap : ∀ t' ∈ Set.Ioo 0 L', |t' - p| ≤ min (L' / 2) (L / 4) →
          |c t' - c p| ≤ L / 4 ∨ 3 * L / 4 ≤ |c t' - c p| := by
        intro t' ht' htp
        have hdt' : dist (γ p) (γ t') = |t' - p| := by
          dsimp only [γ]; rw [sub.pointIso.dist_eq]
          exact sub.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e'
            ⟨hp.1.le, hp.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ (htp.trans (min_le_left _ _))
        rw [← hc_eq p hp, ← hc_eq t' ht'] at hdt'
        have hmint' := Γ.graph.min_abs_sub_le_dist_edgeMap e
          ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩
          ⟨(hc_mem t' ht').1.le, (hc_mem t' ht').2.le⟩
        rw [hdt'] at hmint'
        have hle4 : |t' - p| ≤ L / 4 := htp.trans (min_le_right _ _)
        rcases min_le_iff.mp hmint' with h1 | h2
        · exact Or.inl (h1.trans hle4)
        · right; linarith
      have hc_cont_oo : ContinuousOn c (Set.Ioo 0 L') := by
        rw [Metric.continuousOn_iff]
        intro x hx ε' hε'
        let mₓ := min (c x) (L - c x)
        have hmₓ : 0 < mₓ := lt_min (hc_mem x hx).1 (sub_pos.mpr (hc_mem x hx).2)
        let δ := min (min (x / 2) ((L' - x) / 2))
          (min (min (L' / 2) (L / 4)) (min ε' (mₓ / 2)))
        have hδ : 0 < δ := lt_min (lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2)))
          (lt_min (lt_min (half_pos hL') (by linarith)) (lt_min hε' (half_pos hmₓ)))
        refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
        rw [Real.dist_eq] at hxy ⊢
        have hy_oo : y ∈ Set.Ioo 0 L' := by
          have h1 := (abs_lt.mp (hxy.trans_le (min_le_left _ _))).1
          have h2 := (abs_lt.mp (hxy.trans_le (min_le_left _ _))).2
          exact ⟨by linarith [min_le_left (x / 2) ((L' - x) / 2)],
            by linarith [min_le_right (x / 2) ((L' - x) / 2)]⟩
        have hdy : dist (γ x) (γ y) < min ε' (mₓ / 2) := by
          dsimp only [γ]; rw [sub.pointIso.dist_eq,
            sub.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e'
              ⟨hx.1.le, hx.2.le⟩ ⟨hy_oo.1.le, hy_oo.2.le⟩
              (hxy.le.trans ((min_le_right _ _).trans
                ((min_le_left _ _).trans (min_le_left _ _))))]
          exact hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        rw [← hc_eq x hx, ← hc_eq y hy_oo,
          Γ.graph.dist_edgeMap_eq_min e
            ⟨(hc_mem x hx).1.le, (hc_mem x hx).2.le⟩
            ⟨(hc_mem y hy_oo).1.le, (hc_mem y hy_oo).2.le⟩] at hdy
        have hother : mₓ / 2 ≤ L - |c y - c x| +
            dist (.vertex (Γ.graph.src e) : Γ.graph.Point) (.vertex (Γ.graph.tgt e)) := by
          rcases le_total (c x) (c y) with hle | hge
          · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [(hc_mem y hy_oo).2, min_le_left (c x) (L - c x),
              dist_nonneg (x := (.vertex (Γ.graph.src e) : Γ.graph.Point))
                (y := .vertex (Γ.graph.tgt e))]
          · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
            linarith [(hc_mem y hy_oo).1, min_le_right (c x) (L - c x),
              dist_nonneg (x := (.vertex (Γ.graph.src e) : Γ.graph.Point))
                (y := .vertex (Γ.graph.tgt e))]
        have hlt_A : |c y - c x| < min ε' (mₓ / 2) :=
          (min_lt_iff.mp hdy).resolve_right (fun h ↦ by linarith [min_le_right ε' (mₓ / 2)])
        exact hlt_A.trans_le (min_le_left _ _)
      have hle_quarter : |c q - c p| ≤ L / 4 := by
        let f_d : ℝ → ℝ := fun t' ↦ |c t' - c p|
        have hf_c : ContinuousOn f_d (Set.Ioo 0 L') := (hc_cont_oo.sub continuousOn_const).abs
        let lo := min p q; let hi := max p q
        have hsub_oo : Set.Icc lo hi ⊆ Set.Ioo 0 L' := fun t' ht' ↦
          ⟨(lt_min hp.1 hq.1).trans_le ht'.1, ht'.2.trans_lt (max_lt hp.2 hq.2)⟩
        have hsub_union : Set.Icc lo hi ⊆
            (Set.Ioo 0 L' ∩ f_d ⁻¹' Set.Iio (L / 2)) ∪
              (Set.Ioo 0 L' ∩ f_d ⁻¹' Set.Ioi (L / 2)) := by
          intro t' ht'
          have ht'_pq : |t' - p| ≤ min (L' / 2) (L / 4) := by
            rcases le_total p q with hle | hge
            · have hlo : lo = p := min_eq_left hle; have hhi : hi = q := max_eq_right hle
              rw [hlo] at ht'; rw [hhi] at ht'
              rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)]
              rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hpq; linarith [ht'.2]
            · have hlo : lo = q := min_eq_right hge; have hhi : hi = p := max_eq_left hge
              rw [hlo] at ht'; rw [hhi] at ht'
              rw [abs_of_nonpos (sub_nonpos.mpr ht'.2)]
              rw [abs_of_nonpos (sub_nonpos.mpr hge)] at hpq; linarith [ht'.1]
          rcases hgap t' (hsub_oo ht') ht'_pq with h1 | h2
          · exact Or.inl ⟨hsub_oo ht', by simp only [Set.mem_preimage, Set.mem_Iio, f_d]; linarith⟩
          · exact Or.inr ⟨hsub_oo ht', by simp only [Set.mem_preimage, Set.mem_Ioi, f_d]; linarith⟩
        have hp_cc : p ∈ Set.Icc lo hi := ⟨min_le_left _ _, le_max_left _ _⟩
        have hq_cc : q ∈ Set.Icc lo hi := ⟨min_le_right _ _, le_max_right _ _⟩
        have hsub_left :=
          (isConnected_Icc (min_le_max : lo ≤ hi)).isPreconnected.subset_left_of_subset_union
            (hf_c.isOpen_inter_preimage isOpen_Ioo isOpen_Iio)
            (hf_c.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi)
            (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
              simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi] at h1 h2
              linarith [h1.2, h2.2])
            hsub_union ⟨p, hp_cc, ⟨hp, by dsimp [f_d]; simp [half_pos hL]⟩⟩
        rcases hgap q hq hpq with h1 | h2
        · exact h1
        · exfalso
          have hlt2 := (hsub_left hq_cc).2
          simp only [Set.mem_preimage, Set.mem_Iio, f_d] at hlt2; linarith
      rcases min_le_iff.mp hmin with h1 | h2
      · rw [Γ.graph.dist_edgeMap_eq_min e
          ⟨(hc_mem p hp).1.le, (hc_mem p hp).2.le⟩
          ⟨(hc_mem q hq).1.le, (hc_mem q hq).2.le⟩] at hd
        exact le_antisymm h1 (hd ▸ min_le_left _ _)
      · exfalso; linarith [hpq.trans (min_le_right (L' / 2) (L / 4))]
    rcases linear_of_local_abs_sub_eq hL' (lt_min (half_pos hL') (by linarith)) h_iso_small with
      hplus | hminus
    · let c₀ := c (L' / 2) - L' / 2
      have h_ext : ∀ x ∈ Set.Icc 0 L',
          c₀ + x ∈ Set.Icc 0 L ∧ Γ.graph.edgeMap e (c₀ + x) = γ x := by
        intro x hx
        have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
        have htend : Tendsto (fun t ↦ c₀ + t) (𝓝[Set.Ioo 0 L'] x) (𝓝 (c₀ + x)) :=
          (ContinuousAt.tendsto (f := fun t ↦ c₀ + t) (x := x) (by fun_prop)).mono_left
            nhdsWithin_le_nhds
        have h1 : c₀ + x ∈ Set.Icc 0 L :=
          isClosed_Icc.mem_of_tendsto htend (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlin : c₀ + t = c t := by
              rw [hplus t ht]; dsimp only [c₀]; ring
            rw [hlin]; exact ⟨(hc_mem t ht).1.le, (hc_mem t ht).2.le⟩)
        have h2 : Γ.graph.edgeMap e (c₀ + x) = γ x := by
          have ha := (Γ.graph.continuous_edgeMap e).continuousAt.tendsto.comp htend
          have hb : Tendsto γ (𝓝[Set.Ioo 0 L'] x) (𝓝 (γ x)) :=
            (hγ_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
          have hev : (fun t ↦ Γ.graph.edgeMap e (c₀ + t)) =ᶠ[𝓝[Set.Ioo 0 L'] x] γ := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlin : c₀ + t = c t := by
              rw [hplus t ht]; dsimp only [c₀]; ring
            rw [hlin, hc_eq t ht]
          exact tendsto_nhds_unique (ha.congr' hev) hb
        exact ⟨h1, h2⟩
      obtain ⟨m, b₀, hmb⟩ := (hS_E e).2 c₀ (c₀ + L')
        (by simpa using (h_ext 0 ⟨le_rfl, hL'.le⟩).1.1) (by linarith)
        (h_ext L' ⟨hL'.le, le_rfl⟩).1.2 (by
          rw [Set.disjoint_left]; intro y hyS hyoo
          have ht_oo : y - c₀ ∈ Set.Ioo 0 L' := ⟨by linarith [hyoo.1], by linarith [hyoo.2]⟩
          have hy_eq : c (y - c₀) = y := by
            rw [hplus (y - c₀) ht_oo]; dsimp only [c₀]; ring
          exact hγ_no_BP (y - c₀) ht_oo
            (by rw [← hc_eq (y - c₀) ht_oo, hy_eq]; exact (hS_E e).1 y (Finset.mem_coe.mp hyS)))
      have hc₀_ico : c₀ ∈ Set.Ico 0 L :=
        ⟨by simpa using (h_ext 0 ⟨le_rfl, hL'.le⟩).1.1,
         by linarith [(h_ext L' ⟨hL'.le, le_rfl⟩).1.2]⟩
      obtain ⟨k, hk⟩ := g.piecewiseIntegralAffine.2.1 e c₀ hc₀_ico
      have hm_eq : m = (k : ℝ) := by
        rw [hk]
        symm
        refine rightSlopeOnIcc_eq_of_eq_mul_add (u := c₀) (v := c₀ + L') (c := b₀)
          hc₀_ico.1 (h_ext L' ⟨hL'.le, le_rfl⟩).1.2 le_rfl (by linarith) hmb
      refine ⟨k, fun s hs ↦ ?_⟩
      change g.toFun (γ s) = _
      rw [← (h_ext s hs).2, hmb (c₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩, hm_eq]
      have h0 := hmb c₀ ⟨le_rfl, by linarith⟩
      have h0_ext := (h_ext 0 ⟨le_rfl, hL'.le⟩).2; rw [add_zero] at h0_ext
      have hγ0 : γ 0 = sub.pointIso (.vertex (sub.model.graph.src e')) := by simp [γ]
      rw [h0_ext, hγ0, hm_eq] at h0
      linarith [show (k : ℝ) * (c₀ + s) + b₀ = ((k : ℝ) * c₀ + b₀) + (k : ℝ) * s by ring]
    · let c₀ := c (L' / 2) + L' / 2
      have h_ext : ∀ x ∈ Set.Icc 0 L',
          c₀ - x ∈ Set.Icc 0 L ∧ Γ.graph.edgeMap e (c₀ - x) = γ x := by
        intro x hx
        have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
        have htend : Tendsto (fun t ↦ c₀ - t) (𝓝[Set.Ioo 0 L'] x) (𝓝 (c₀ - x)) :=
          (ContinuousAt.tendsto (f := fun t ↦ c₀ - t) (x := x) (by fun_prop)).mono_left
            nhdsWithin_le_nhds
        have h1 : c₀ - x ∈ Set.Icc 0 L :=
          isClosed_Icc.mem_of_tendsto htend (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlin : c₀ - t = c t := by
              rw [hminus t ht]; dsimp only [c₀]; ring
            rw [hlin]; exact ⟨(hc_mem t ht).1.le, (hc_mem t ht).2.le⟩)
        have h2 : Γ.graph.edgeMap e (c₀ - x) = γ x := by
          have ha := (Γ.graph.continuous_edgeMap e).continuousAt.tendsto.comp htend
          have hb : Tendsto γ (𝓝[Set.Ioo 0 L'] x) (𝓝 (γ x)) :=
            (hγ_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
          have hev : (fun t ↦ Γ.graph.edgeMap e (c₀ - t)) =ᶠ[𝓝[Set.Ioo 0 L'] x] γ := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlin : c₀ - t = c t := by
              rw [hminus t ht]; dsimp only [c₀]; ring
            rw [hlin, hc_eq t ht]
          exact tendsto_nhds_unique (ha.congr' hev) hb
        exact ⟨h1, h2⟩
      obtain ⟨m, b₀, hmb⟩ := (hS_E e).2 (c₀ - L') c₀
        (h_ext L' ⟨hL'.le, le_rfl⟩).1.1 (by linarith)
        (by simpa using (h_ext 0 ⟨le_rfl, hL'.le⟩).1.2) (by
          rw [Set.disjoint_left]; intro y hyS hyoo
          have ht_oo : c₀ - y ∈ Set.Ioo 0 L' := ⟨by linarith [hyoo.2], by linarith [hyoo.1]⟩
          have hy_eq : c (c₀ - y) = y := by
            rw [hminus (c₀ - y) ht_oo]; dsimp only [c₀]; ring
          exact hγ_no_BP (c₀ - y) ht_oo
            (by rw [← hc_eq (c₀ - y) ht_oo, hy_eq]; exact (hS_E e).1 y (Finset.mem_coe.mp hyS)))
      have hc₀_ico : c₀ - L' ∈ Set.Ico 0 L :=
        ⟨(h_ext L' ⟨hL'.le, le_rfl⟩).1.1,
         by linarith [show c₀ ≤ L by simpa using (h_ext 0 ⟨le_rfl, hL'.le⟩).1.2]⟩
      obtain ⟨k, hk⟩ := g.piecewiseIntegralAffine.2.1 e (c₀ - L') hc₀_ico
      have hm_eq : m = (k : ℝ) := by
        rw [hk]
        symm
        refine rightSlopeOnIcc_eq_of_eq_mul_add (u := c₀ - L') (v := c₀) (c := b₀)
          hc₀_ico.1 (by simpa using (h_ext 0 ⟨le_rfl, hL'.le⟩).1.2) le_rfl (by linarith) hmb
      refine ⟨-k, fun s hs ↦ ?_⟩
      change g.toFun (γ s) = _
      rw [← (h_ext s hs).2, hmb (c₀ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, hm_eq]
      have h0 := hmb c₀ ⟨by linarith, le_rfl⟩
      have h0_ext := (h_ext 0 ⟨le_rfl, hL'.le⟩).2; rw [sub_zero] at h0_ext
      have hγ0 : γ 0 = sub.pointIso (.vertex (sub.model.graph.src e')) := by simp [γ]
      rw [h0_ext, hγ0, hm_eq] at h0
      push_cast
      linarith [show (k : ℝ) * (c₀ - s) + b₀ = ((k : ℝ) * c₀ + b₀) + -(k : ℝ) * s by ring]
  · let c : ℝ → ℝ :=
      fun s ↦ if h : γ s ∈ Γ.graph.openRaySet r then (Classical.choose h).1 else 0
    have hc_mem : ∀ s ∈ Set.Ioo 0 L', 0 < c s := fun s hs ↦ by
      have hm := h_all_r s hs
      dsimp only [c]
      rw [dite_eq_left_of_eq_true (eq_true hm)]
      exact (Classical.choose hm).2
    have hc_eq : ∀ s ∈ Set.Ioo 0 L', Γ.graph.rayMap r (c s) = γ s := fun s hs ↦ by
      have hm := h_all_r s hs
      dsimp only [c]
      rw [dite_eq_left_of_eq_true (eq_true hm)]
      rw [Γ.graph.rayMap_coe_Ioi r (Classical.choose hm)]
      exact Classical.choose_spec hm
    have h_iso_r : ∀ p ∈ Set.Ioo 0 L', ∀ q ∈ Set.Ioo 0 L',
        |q - p| ≤ L' / 2 → |c q - c p| = |q - p| := by
      intro p hp q hq hpq
      have hd : dist (γ p) (γ q) = |q - p| := by
        dsimp only [γ]; rw [sub.pointIso.dist_eq]
        exact sub.model.graph.dist_edgeMap_eq_abs_sub_of_le_half e'
          ⟨hp.1.le, hp.2.le⟩ ⟨hq.1.le, hq.2.le⟩ hpq
      rwa [← hc_eq p hp, ← hc_eq q hq,
        Γ.graph.dist_rayMap_eq_abs_sub r (hc_mem p hp).le (hc_mem q hq).le] at hd
    rcases linear_of_local_abs_sub_eq hL' (half_pos hL') h_iso_r with hplus | hminus
    · let c₀ := c (L' / 2) - L' / 2
      have h_ext : ∀ x ∈ Set.Icc 0 L', 0 ≤ c₀ + x ∧ Γ.graph.rayMap r (c₀ + x) = γ x := by
        intro x hx
        have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
        have htend : Tendsto (fun t ↦ c₀ + t) (𝓝[Set.Ioo 0 L'] x) (𝓝 (c₀ + x)) :=
          (ContinuousAt.tendsto (f := fun t ↦ c₀ + t) (x := x) (by fun_prop)).mono_left
            nhdsWithin_le_nhds
        have h1 : 0 ≤ c₀ + x :=
          isClosed_Ici.mem_of_tendsto htend (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlin : c₀ + t = c t := by
              rw [hplus t ht]; dsimp only [c₀]; ring
            exact hlin ▸ (hc_mem t ht).le)
        have h2 : Γ.graph.rayMap r (c₀ + x) = γ x := by
          have ha := (Γ.graph.continuous_rayMap r).continuousAt.tendsto.comp htend
          have hb : Tendsto γ (𝓝[Set.Ioo 0 L'] x) (𝓝 (γ x)) :=
            (hγ_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
          have hev : (fun t ↦ Γ.graph.rayMap r (c₀ + t)) =ᶠ[𝓝[Set.Ioo 0 L'] x] γ := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlin : c₀ + t = c t := by
              rw [hplus t ht]; dsimp only [c₀]; ring
            rw [hlin, hc_eq t ht]
          exact tendsto_nhds_unique (ha.congr' hev) hb
        exact ⟨h1, h2⟩
      obtain ⟨m, b₀, hmb⟩ := (hS_R r).2 c₀ (c₀ + L')
        (by simpa using (h_ext 0 ⟨le_rfl, hL'.le⟩).1) (by linarith) (by
          rw [Set.disjoint_left]; intro y hyS hyoo
          have ht_oo : y - c₀ ∈ Set.Ioo 0 L' := ⟨by linarith [hyoo.1], by linarith [hyoo.2]⟩
          have hy_eq : c (y - c₀) = y := by
            rw [hplus (y - c₀) ht_oo]; dsimp only [c₀]; ring
          exact hγ_no_BP (y - c₀) ht_oo
            (by rw [← hc_eq (y - c₀) ht_oo, hy_eq]; exact (hS_R r).1 y (Finset.mem_coe.mp hyS)))
      have hc₀_nn : 0 ≤ c₀ := by simpa using (h_ext 0 ⟨le_rfl, hL'.le⟩).1
      obtain ⟨k, hk⟩ := g.piecewiseIntegralAffine.2.2 r c₀ hc₀_nn
      have hm_eq : m = (k : ℝ) := by
        rw [hk, rightSlopeOnIci_eq_Icc (B := c₀ + L' + 1)
          (g.piecewiseIntegralAffine.1.2 r) hc₀_nn (by linarith)]
        symm
        refine rightSlopeOnIcc_eq_of_eq_mul_add (u := c₀) (v := c₀ + L') (c := b₀)
          hc₀_nn (by linarith) le_rfl (by linarith) hmb
      refine ⟨k, fun s hs ↦ ?_⟩
      change g.toFun (γ s) = _
      rw [← (h_ext s hs).2, hmb (c₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩, hm_eq]
      have h0 := hmb c₀ ⟨le_rfl, by linarith⟩
      have h0_ext := (h_ext 0 ⟨le_rfl, hL'.le⟩).2; rw [add_zero] at h0_ext
      have hγ0 : γ 0 = sub.pointIso (.vertex (sub.model.graph.src e')) := by simp [γ]
      rw [h0_ext, hγ0, hm_eq] at h0
      linarith [show (k : ℝ) * (c₀ + s) + b₀ = ((k : ℝ) * c₀ + b₀) + (k : ℝ) * s by ring]
    · let c₀ := c (L' / 2) + L' / 2
      have h_ext : ∀ x ∈ Set.Icc 0 L', 0 ≤ c₀ - x ∧ Γ.graph.rayMap r (c₀ - x) = γ x := by
        intro x hx
        have hnhds : (𝓝[Set.Ioo 0 L'] x).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hL'.ne]; exact hx)
        have htend : Tendsto (fun t ↦ c₀ - t) (𝓝[Set.Ioo 0 L'] x) (𝓝 (c₀ - x)) :=
          (ContinuousAt.tendsto (f := fun t ↦ c₀ - t) (x := x) (by fun_prop)).mono_left
            nhdsWithin_le_nhds
        have h1 : 0 ≤ c₀ - x :=
          isClosed_Ici.mem_of_tendsto htend (by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlin : c₀ - t = c t := by
              rw [hminus t ht]; dsimp only [c₀]; ring
            exact hlin ▸ (hc_mem t ht).le)
        have h2 : Γ.graph.rayMap r (c₀ - x) = γ x := by
          have ha := (Γ.graph.continuous_rayMap r).continuousAt.tendsto.comp htend
          have hb : Tendsto γ (𝓝[Set.Ioo 0 L'] x) (𝓝 (γ x)) :=
            (hγ_cont.continuousWithinAt hx).mono Set.Ioo_subset_Icc_self
          have hev : (fun t ↦ Γ.graph.rayMap r (c₀ - t)) =ᶠ[𝓝[Set.Ioo 0 L'] x] γ := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have hlin : c₀ - t = c t := by
              rw [hminus t ht]; dsimp only [c₀]; ring
            rw [hlin, hc_eq t ht]
          exact tendsto_nhds_unique (ha.congr' hev) hb
        exact ⟨h1, h2⟩
      obtain ⟨m, b₀, hmb⟩ := (hS_R r).2 (c₀ - L') c₀
        (h_ext L' ⟨hL'.le, le_rfl⟩).1 (by linarith) (by
          rw [Set.disjoint_left]; intro y hyS hyoo
          have ht_oo : c₀ - y ∈ Set.Ioo 0 L' := ⟨by linarith [hyoo.2], by linarith [hyoo.1]⟩
          have hy_eq : c (c₀ - y) = y := by
            rw [hminus (c₀ - y) ht_oo]; dsimp only [c₀]; ring
          exact hγ_no_BP (c₀ - y) ht_oo
            (by rw [← hc_eq (c₀ - y) ht_oo, hy_eq]; exact (hS_R r).1 y (Finset.mem_coe.mp hyS)))
      have hc₀_nn : 0 ≤ c₀ - L' := (h_ext L' ⟨hL'.le, le_rfl⟩).1
      obtain ⟨k, hk⟩ := g.piecewiseIntegralAffine.2.2 r (c₀ - L') hc₀_nn
      have hm_eq : m = (k : ℝ) := by
        rw [hk, rightSlopeOnIci_eq_Icc (B := c₀ + 1)
          (g.piecewiseIntegralAffine.1.2 r) hc₀_nn (by linarith)]
        symm
        refine rightSlopeOnIcc_eq_of_eq_mul_add (u := c₀ - L') (v := c₀) (c := b₀)
          hc₀_nn (by linarith) le_rfl (by linarith) hmb
      refine ⟨-k, fun s hs ↦ ?_⟩
      change g.toFun (γ s) = _
      rw [← (h_ext s hs).2, hmb (c₀ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, hm_eq]
      have h0 := hmb c₀ ⟨by linarith, le_rfl⟩
      have h0_ext := (h_ext 0 ⟨le_rfl, hL'.le⟩).2; rw [sub_zero] at h0_ext
      have hγ0 : γ 0 = sub.pointIso (.vertex (sub.model.graph.src e')) := by simp [γ]
      rw [h0_ext, hγ0, hm_eq] at h0
      push_cast
      linarith [show (k : ℝ) * (c₀ - s) + b₀ = ((k : ℝ) * c₀ + b₀) + -(k : ℝ) * s by ring]

/-- Global vertex Lipschitz bound for a function that is affine with integral slope bounded by $N$
on every bounded edge and constant on every ray. -/
lemma vertex_lip_bound_of_edge_affine {H : TropicalCurve.{u}}
    (f : H.graph.Point → ℝ) (N : ℕ)
    (hE : ∀ e : H.BEdge, ∃ k : ℤ, k.natAbs ≤ N ∧
      ∀ s ∈ Set.Icc 0 (H.graph.edgeLen e),
        f (H.graph.edgeMap e s) = f (.vertex (H.graph.src e)) + (k : ℝ) * s)
    (hR : ∀ (r : H.Ray) (s : ℝ), 0 ≤ s →
      f (H.graph.rayMap r s) = f (.vertex (H.graph.rayOrigin r)))
    (u v : H.V) :
    |f (.vertex v) - f (.vertex u)| ≤ (N : ℝ) * dist (.vertex u : H.graph.Point) (.vertex v) := by
  have hbound : ∀ M : ℝ, 0 < M → (N : ℝ) ≤ M →
      |f (.vertex v) - f (.vertex u)| ≤ M * dist (.vertex u : H.graph.Point) (.vertex v) := by
    intro M hM_pos hNM
    let g : H.graph.Point → ℝ := fun z ↦ f z / M
    have hlip := H.graph.abs_sub_le_dist_of_edge_ray_lipschitz (f := g)
      (fun e s hs t ht ↦ by
        obtain ⟨k, hkN, hk_eq⟩ := hE e
        dsimp only [g]
        rw [← sub_div, abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos,
          hk_eq t ht, hk_eq s hs]
        have hdiff : f (.vertex (H.graph.src e)) + (k : ℝ) * t -
            (f (.vertex (H.graph.src e)) + (k : ℝ) * s) = (k : ℝ) * (t - s) := by ring
        rw [hdiff, abs_mul]
        have hk_le : |(k : ℝ)| ≤ M := by
          have h1 : |(k : ℝ)| = (k.natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have h2 : (k.natAbs : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hkN
          linarith
        calc |(k : ℝ)| * |t - s| ≤ M * |t - s| :=
              mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)
          _ = |t - s| * M := mul_comm _ _)
      (fun r s hs t ht ↦ by
        dsimp only [g]
        rw [hR r t ht, hR r s hs, sub_self, abs_zero]
        exact abs_nonneg _)
      (.vertex u) (.vertex v)
    dsimp only [g] at hlip
    rw [← sub_div, abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos, mul_comm] at hlip
    exact hlip
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Nat.cast_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    let d : ℝ := dist (.vertex u : H.graph.Point) (.vertex v)
    have hd_nn : 0 ≤ d := dist_nonneg
    let M : ℝ := |f (.vertex v) - f (.vertex u)| / (2 * (d + 1))
    have hM_pos : 0 < M := div_pos hlt (by linarith)
    have hM_le := hbound M hM_pos (by rw [Nat.cast_zero]; exact hM_pos.le)
    have hlt2 : M * d < |f (.vertex v) - f (.vertex u)| := by
      dsimp only [M]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (d + 1))]
      nlinarith
    linarith
  · exact hbound (N : ℝ) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) le_rfl

end PullbackAgreement

end Papers.arxiv_2304_03508
