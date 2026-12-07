module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Semenov, Alexander Shen, Nikolay
Vereshchagin, "Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)",
arXiv:2303.13185 (v2), https://arxiv.org/abs/2303.13185. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2303_13185.ResourceEquivalence
public import Papers.arxiv_2303_13185.Stochasticity

import PaperLib.Computability.KolmogorovComplexity.Symmetry

/-!
# Section 4: Epigraph Geometry and the Canonical Kolmogorov Curves

Formalization of epigraph geometry and the three Kolmogorov curves (plus Endnote 13) from
Section 4 (*Равносильность трёх подходов*, lines 577–614) of Alexey Semenov, Alexander Shen, and
Nikolay Vereshchagin, *Kolmogorov's Last Discovery? (Kolmogorov and algorithmic statistics)*
(`arXiv:2303.13185v2`), under standard Lean axioms:

- **Plane epigraphs and $\ell_\infty$ $r$-neighborhood covering**:
  `Papers.«arxiv-2303.13185».upperGraph` on `ℕ → EReal` and
  `Papers.«arxiv-2303.13185».IsWithinNeighborhood` on `Set (ℕ × ℝ)`.
- **The three canonical Kolmogorov curves and Endnote 13**:
  `Papers.«arxiv-2303.13185».resourceCurve`, `Papers.«arxiv-2303.13185».optCurve`,
  `Papers.«arxiv-2303.13185».stochCurve`, `Papers.«arxiv-2303.13185».stochNatCurve`,
  `Papers.«arxiv-2303.13185».enumUpperGraph`, and
  `Papers.«arxiv-2303.13185».literalEnumUpperGraph` (with its $\Omega(n)$ separation from
  `optCurve` on incompressible strings).

## Formalization notes

In Endnote 13 (`kolmogorov-algorithmic-statistics.tex`, lines 611–612), the Gács–Tromp–Vitányi
enumeration marks $(m - s, s)$ ("complexity $m - s$ and size $s$"), which are structure-function
coordinates $(k, H_k(x))$ rather than optimality-deficiency coordinates
$(k, k + H_k(x) - C(x)) = (m - s, m - C(x))$. `Papers.«arxiv-2303.13185».literalEnumUpperGraph`
formalizes the literal $(m - s, s)$ set and
`Papers.«arxiv-2303.13185».not_global_optCurve_literalEnumUpperGraph_equiv` proves its $\Omega(n)$
separation from `optCurve` on incompressible strings, while `enumUpperGraph` formalizes the
optimality-deficiency shift $(m - s, m - C(x))$ proved $O(\log n)$-equivalent to `optCurve` in
`Papers.«arxiv-2303.13185».exists_enumUpperGraph_optCurve_equiv`.
-/

public section

namespace Papers.arxiv_2303_13185

open Computability

/-! ### 1. Logarithmic Calibration and Level-Model Helpers -/

section Preliminaries

private lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans h)

private lemma log2_le_of_le_linear {k n A B : ℕ} (h : k ≤ A * n + B) :
    Nat.log2 k ≤ Nat.log2 (n + 2) + A + B := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h₁ : n + 3 ≤ 2 ^ (Nat.log2 (n + 2) + 1) := Nat.lt_log2_self
    have h₂ : A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self
    have h₃ : B + 1 ≤ 2 ^ B := Nat.lt_two_pow_self
    have hlt : k < (n + 3) * (A + 1) * (B + 1) := calc
      k ≤ A * n + B := h
      _ < A * n + B + 1 + A * n * B := by omega
      _ = (A * n + 1) * (B + 1) := by ring
      _ ≤ (A * n + n + 3 * A + 3) * (B + 1) := Nat.mul_le_mul_right (B + 1) (by omega)
      _ = (n + 3) * (A + 1) * (B + 1) := by ring
    have hpow : (n + 3) * (A + 1) * (B + 1) ≤ 2 ^ (Nat.log2 (n + 2) + A + B + 1) := by
      rw [show Nat.log2 (n + 2) + A + B + 1 = (Nat.log2 (n + 2) + 1) + A + B by omega,
        Nat.pow_add, Nat.pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
    exact Nat.le_of_lt_succ ((Nat.log2_lt hk).mpr (hlt.trans_le hpow))

private lemma nat_clog_two_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 m + 1 := by
  rcases eq_or_lt_of_le hm with rfl | hgt
  · simp
  · have hpos := Nat.clog_pos (by decide : 1 < 2) hgt
    have hlt : Nat.clog 2 m - 1 < Nat.clog 2 m := by omega
    have hnat : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hlt
    have hcast : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hnat
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) hcast
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
      Nat.cast_sub hpos, Nat.cast_one] at hlog
    linarith

private lemma nat_log2_le_logb {k : ℕ} (hk : 1 ≤ k) : (Nat.log2 k : ℝ) ≤ Real.logb 2 k := by
  have hcast : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hcast
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, ← Nat.log2_eq_log_two] at hlog

private lemma logb_two_lt_nat_log2_add_one {m : ℕ} (hm : 1 ≤ m) :
    Real.logb 2 (m : ℝ) < (Nat.log2 m : ℝ) + 1 := by
  have hlt : (m : ℝ) < (2 : ℝ) ^ (Nat.log2 m + 1) := by exact_mod_cast (@Nat.lt_log2_self m)
  have hlog := Real.logb_lt_logb one_lt_two (by exact_mod_cast hm) hlt
  rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add,
    Nat.cast_one] at hlog

private lemma logb_two_add_two_nonneg (n : ℕ) : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
  Real.logb_nonneg one_lt_two (by linarith)

private lemma cast_log2_linear_le_logb {a₁ a₀ c₁ c₀ n : ℕ} (h₁ : a₁ ≤ c₁) (h₀ : a₀ ≤ c₀) :
    ((a₁ * Nat.log2 (n + 2) + a₀ : ℕ) : ℝ) ≤ (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  have hcast : ((a₁ * Nat.log2 (n + 2) + a₀ : ℕ) : ℝ) =
      (a₁ : ℝ) * (Nat.log2 (n + 2) : ℝ) + (a₀ : ℝ) := by push_cast; ring
  have hlog : (Nat.log2 (n + 2) : ℝ) ≤ Real.logb 2 (n + 2) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using nat_log2_le_logb (k := n + 2) (by omega)
  have hm₁ := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg a₁)
  have hm₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (logb_two_add_two_nonneg n)
  have hc₀ : (a₀ : ℝ) ≤ (c₀ : ℝ) := Nat.cast_le.mpr h₀
  linarith

private lemma logb_linear_mono {a₁ a₀ c₁ c₀ n : ℕ} (h₁ : a₁ ≤ c₁) (h₀ : a₀ ≤ c₀) :
    (a₁ : ℝ) * Real.logb 2 (n + 2) + (a₀ : ℝ) ≤ (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (logb_two_add_two_nonneg n)
  have hc : (a₀ : ℝ) ≤ (c₀ : ℝ) := Nat.cast_le.mpr h₀
  linarith

private lemma primrec_two_pow : Primrec (fun s : ℕ ↦ 2 ^ s) := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_double.comp Primrec.snd).to₂).of_eq fun s ↦ ?_
  dsimp only [id_eq]
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', ih, Nat.pow_succ]; ring

private lemma encodeFinset_toFinset_of_pairwise {L : List (List Bool)} (hL : L.Pairwise (· < ·)) :
    encodeFinset L.toFinset = encodeSortedList L := by
  have hsort : finsetSortedList L.toFinset = L := by
    rw [finsetSortedList_def]
    exact (List.toFinset_sort (· ≤ ·) (hL.imp ne_of_lt)).mpr (hL.imp le_of_lt)
  rw [encodeFinset_def, hsort]

private lemma exists_level_model_of_finset :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      ∀ S : Finset (List Bool), x ∈ S →
        ∃ S₀ : Finset (List Bool),
          x ∈ S₀ ∧ S₀ ⊆ stringsOfLength n ∧
          plainComplexitySet S₀ ≤ plainComplexitySet S + c₁ * Nat.log2 (n + 2) + c₀ ∧
          optDeficiency x S₀ ≤
            optDeficiency x S + (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ) := by
  obtain ⟨a₁, a₀, heq⟩ := exists_resource_optDeficiency_upperGraph_equiv
  refine ⟨2 * a₁, 2 * a₀, fun n x hxlen S hxS ↦ ?_⟩
  obtain ⟨m, hm_bb, hm_def⟩ :=
    (heq n x hxlen (plainComplexitySet S) (optDeficiency x S)).1 ⟨S, hxS, le_rfl, le_rfl⟩
  obtain ⟨S₀, hxS₀, hsub, hcomp, hdef⟩ :=
    (heq n x hxlen (plainComplexitySet S + a₁ * Nat.log2 (n + 2) + a₀)
      (optDeficiency x S + (a₁ : ℝ) * Real.logb 2 (n + 2) + (a₀ : ℝ))).2 ⟨m, hm_bb, hm_def⟩
  refine ⟨S₀, hxS₀, hsub, ?_, ?_⟩
  · have hring : a₁ * Nat.log2 (n + 2) + a₁ * Nat.log2 (n + 2) = 2 * a₁ * Nat.log2 (n + 2) := by
      ring
    omega
  · push_cast; linarith

end Preliminaries

/-! ### 2. Epigraphs (`upperGraph`) and $\ell_\infty$ $r$-Neighborhood Covering -/

section EpigraphAndNeighborhood

/-- The upper-graph (epigraph) of an `EReal`-valued function `f : ℕ → EReal`, consisting of all
plane points `p : ℕ × ℝ` whose second coordinate `(p.2 : EReal)` is at least `f p.1`. -/
def upperGraph (f : ℕ → EReal) : Set (ℕ × ℝ) :=
  {p | f p.1 ≤ (p.2 : EReal)}

lemma upperGraph_def (f : ℕ → EReal) : upperGraph f = {p | f p.1 ≤ (p.2 : EReal)} := by rfl

@[simp, grind =]
lemma mem_upperGraph_iff {f : ℕ → EReal} {p : ℕ × ℝ} :
    p ∈ upperGraph f ↔ f p.1 ≤ (p.2 : EReal) := Iff.rfl

/-- Pointwise order reversal on `Papers.«arxiv-2303.13185».upperGraph`: if `f ≤ g`, then
`upperGraph g ⊆ upperGraph f`. -/
theorem upperGraph_antitone {f g : ℕ → EReal} (h : f ≤ g) : upperGraph g ⊆ upperGraph f :=
  fun p hp ↦ (h p.1).trans hp

/-- Upward vertical closure of `Papers.«arxiv-2303.13185».upperGraph`. -/
theorem mem_upperGraph_of_le {f : ℕ → EReal} {k : ℕ} {y₁ y₂ : ℝ}
    (hmem : (k, y₁) ∈ upperGraph f) (hy : y₁ ≤ y₂) : (k, y₂) ∈ upperGraph f :=
  hmem.trans (EReal.coe_le_coe_iff.mpr hy)

/-- Coordinatewise upward closure of `Papers.«arxiv-2303.13185».upperGraph` for antitone
functions. -/
theorem mem_upperGraph_of_antitone {f : ℕ → EReal} (hf : Antitone f) {k₁ k₂ : ℕ} {y₁ y₂ : ℝ}
    (hmem : (k₁, y₁) ∈ upperGraph f) (hk : k₁ ≤ k₂) (hy : y₁ ≤ y₂) :
    (k₂, y₂) ∈ upperGraph f :=
  (hf hk).trans (mem_upperGraph_of_le hmem hy)

/-- Plane $\ell_\infty$ $r$-neighborhood covering on `ℕ × ℝ`: every point `p ∈ U` lies within
coordinatewise distance `r` of some point `q ∈ V`. -/
def IsWithinNeighborhood (r : ℝ) (U V : Set (ℕ × ℝ)) : Prop :=
  ∀ p ∈ U, ∃ q ∈ V, |(p.1 : ℝ) - (q.1 : ℝ)| ≤ r ∧ |p.2 - q.2| ≤ r

lemma isWithinNeighborhood_def (r : ℝ) (U V : Set (ℕ × ℝ)) :
    IsWithinNeighborhood r U V =
      (∀ p ∈ U, ∃ q ∈ V, |(p.1 : ℝ) - (q.1 : ℝ)| ≤ r ∧ |p.2 - q.2| ≤ r) := by rfl

lemma isWithinNeighborhood_iff {r : ℝ} {U V : Set (ℕ × ℝ)} :
    IsWithinNeighborhood r U V ↔
      ∀ p ∈ U, ∃ q ∈ V, |(p.1 : ℝ) - (q.1 : ℝ)| ≤ r ∧ |p.2 - q.2| ≤ r := Iff.rfl

/-- Subset inclusion implies `Papers.«arxiv-2303.13185».IsWithinNeighborhood r U V` for every
nonnegative radius `0 ≤ r`. -/
theorem IsWithinNeighborhood.of_subset {r : ℝ} {U V : Set (ℕ × ℝ)} (hr : 0 ≤ r) (hUV : U ⊆ V) :
    IsWithinNeighborhood r U V :=
  fun p hp ↦ ⟨p, hUV hp, by simpa using hr, by simpa using hr⟩

/-- Reflexivity of `Papers.«arxiv-2303.13185».IsWithinNeighborhood` for `0 ≤ r`. -/
theorem IsWithinNeighborhood.refl {r : ℝ} (hr : 0 ≤ r) (U : Set (ℕ × ℝ)) :
    IsWithinNeighborhood r U U :=
  IsWithinNeighborhood.of_subset hr Set.Subset.rfl

/-- Radius monotonicity of `Papers.«arxiv-2303.13185».IsWithinNeighborhood`. -/
theorem IsWithinNeighborhood.mono {r₁ r₂ : ℝ} {U V : Set (ℕ × ℝ)}
    (h : IsWithinNeighborhood r₁ U V) (hr : r₁ ≤ r₂) : IsWithinNeighborhood r₂ U V :=
  fun p hp ↦ by
    obtain ⟨q, hq, h₁, h₂⟩ := h p hp
    exact ⟨q, hq, h₁.trans hr, h₂.trans hr⟩

/-- Triangle-inequality transitivity of `Papers.«arxiv-2303.13185».IsWithinNeighborhood`. -/
theorem IsWithinNeighborhood.trans {r₁ r₂ : ℝ} {U V W : Set (ℕ × ℝ)}
    (hUV : IsWithinNeighborhood r₁ U V) (hVW : IsWithinNeighborhood r₂ V W) :
    IsWithinNeighborhood (r₁ + r₂) U W :=
  fun p hp ↦ by
    obtain ⟨q, hq, h₁, h₂⟩ := hUV p hp
    obtain ⟨w, hw, k₁, k₂⟩ := hVW q hq
    refine ⟨w, hw, ?_, ?_⟩
    · calc |(p.1 : ℝ) - (w.1 : ℝ)|
          = |((p.1 : ℝ) - (q.1 : ℝ)) + ((q.1 : ℝ) - (w.1 : ℝ))| := by ring_nf
        _ ≤ |(p.1 : ℝ) - (q.1 : ℝ)| + |(q.1 : ℝ) - (w.1 : ℝ)| := abs_add_le _ _
        _ ≤ r₁ + r₂ := add_le_add h₁ k₁
    · calc |p.2 - w.2|
          = |(p.2 - q.2) + (q.2 - w.2)| := by ring_nf
        _ ≤ |p.2 - q.2| + |q.2 - w.2| := abs_add_le _ _
        _ ≤ r₁ + r₂ := add_le_add h₂ k₂

private lemma abs_natCast_sub_le_of_le_add {k k' Δ : ℕ} {r : ℝ}
    (hlo : k ≤ k') (hhi : k' ≤ k + Δ) (hΔ : (Δ : ℝ) ≤ r) :
    |(k : ℝ) - (k' : ℝ)| ≤ r := by
  have hk_le : (k : ℝ) ≤ (k' : ℝ) := Nat.cast_le.mpr hlo
  have hk_hi : (k' : ℝ) ≤ (k : ℝ) + (Δ : ℝ) := by exact_mod_cast hhi
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk_le)]; linarith

private lemma abs_sub_max_le {y v r : ℝ} (hr : 0 ≤ r) (hv : v ≤ y + r) : |y - max y v| ≤ r := by
  rcases le_total v y with hvy | hyv
  · rw [max_eq_left hvy, sub_self, abs_zero]; exact hr
  · rw [max_eq_right hyv, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyv)]; linarith

private lemma mem_upperGraph_shift_of_le {g : ℕ → EReal} {k k' : ℕ} {y v r : ℝ}
    (hr : 0 ≤ r) (hk : |(k : ℝ) - (k' : ℝ)| ≤ r)
    (hg : g k' ≤ (v : EReal)) (hv : v ≤ y + r) :
    ∃ q ∈ upperGraph g, |(k : ℝ) - (q.1 : ℝ)| ≤ r ∧ |y - q.2| ≤ r :=
  ⟨(k', max y v), hg.trans (EReal.coe_le_coe_iff.mpr (le_max_right y v)), hk, abs_sub_max_le hr hv⟩

end EpigraphAndNeighborhood

/-! ### 3. The Three Canonical Algorithmic-Statistics Curves and Endnote 13 -/

section CanonicalCurves

/-- Kolmogorov's resource-bounded complexity curve $k \mapsto C^{B(k)}(x) - C(x)$ (`EReal`-valued,
equal to `⊤` when no program produces `x` within `Papers.«arxiv-2303.13185».busyBeaver k`
steps). -/
noncomputable def resourceCurve (x : List Bool) (k : ℕ) : EReal :=
  match plainComplexityBounded (busyBeaver k) x with
  | ⊤ => ⊤
  | (m : ℕ) => (((m : ℝ) - (plainComplexity x : ℝ) : ℝ) : EReal)

lemma resourceCurve_def (x : List Bool) (k : ℕ) :
    resourceCurve x k =
      match plainComplexityBounded (busyBeaver k) x with
      | ⊤ => ⊤
      | (m : ℕ) => (((m : ℝ) - (plainComplexity x : ℝ) : ℝ) : EReal) := by rfl

/-- At `k = 0`, `Papers.«arxiv-2303.13185».busyBeaver 0 = 0`, so
`Papers.«arxiv-2303.13185».resourceCurve x 0 = ⊤`. -/
@[simp, grind =]
theorem resourceCurve_zero (x : List Bool) : resourceCurve x 0 = ⊤ := by
  rw [resourceCurve_def, busyBeaver_zero, plainComplexityBounded_zero]; rfl

/-- For every binary word `x`, `k ↦ Papers.«arxiv-2303.13185».resourceCurve x k` is antitone. -/
theorem antitone_resourceCurve (x : List Bool) : Antitone (resourceCurve x) := by
  intro k₁ k₂ hk
  have hle : plainComplexityBounded (busyBeaver k₂) x ≤ plainComplexityBounded (busyBeaver k₁) x :=
    antitone_plainComplexityBounded_busyBeaver x hk
  rw [resourceCurve_def, resourceCurve_def]
  cases h₁ : plainComplexityBounded (busyBeaver k₁) x with
  | top => exact le_top
  | coe m₁ =>
    rw [h₁] at hle
    cases h₂ : plainComplexityBounded (busyBeaver k₂) x with
    | top => rw [h₂] at hle; exact absurd hle (WithTop.not_top_le_coe m₁)
    | coe m₂ =>
      rw [h₂] at hle
      dsimp only
      have hm : (m₂ : ℝ) ≤ (m₁ : ℝ) := Nat.cast_le.mpr (WithTop.coe_le_coe.mp hle)
      exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- `Papers.«arxiv-2303.13185».resourceCurve x k` is nonnegative for all `x` and `k`. -/
theorem resourceCurve_nonneg (x : List Bool) (k : ℕ) : 0 ≤ resourceCurve x k := by
  rw [resourceCurve_def]
  cases h : plainComplexityBounded (busyBeaver k) x with
  | top => exact le_top
  | coe m =>
    dsimp only
    have hle := plainComplexity_le_plainComplexityBounded (busyBeaver k) x
    rw [h] at hle
    have hcx : (plainComplexity x : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (WithTop.coe_le_coe.mp hle)
    exact EReal.coe_nonneg.mpr (by linarith)

/-- Stabilization of `Papers.«arxiv-2303.13185».resourceCurve x k` to `0` once
`Computability.plainComplexity x + c ≤ k`. -/
theorem exists_resourceCurve_eq_zero :
    ∃ c : ℕ, ∀ x : List Bool, ∀ k : ℕ,
      plainComplexity x + c ≤ k → resourceCurve x k = 0 := by
  obtain ⟨c, hc⟩ := exists_plainComplexityBounded_busyBeaver_eq
  refine ⟨c, fun x k hk ↦ ?_⟩
  rw [resourceCurve_def, hc x k hk]
  dsimp only
  rw [sub_self, EReal.coe_zero]

/-- Epigraph membership bridge for `Papers.«arxiv-2303.13185».resourceCurve`. -/
theorem mem_upperGraph_resourceCurve_iff {x : List Bool} {k : ℕ} {y : ℝ} :
    (k, y) ∈ upperGraph (resourceCurve x) ↔
      ∃ m : ℕ, plainComplexityBounded (busyBeaver k) x ≤ (m : ℕ∞) ∧
        (m : ℝ) - (plainComplexity x : ℝ) ≤ y := by
  rw [mem_upperGraph_iff, resourceCurve_def]
  dsimp only
  cases h : plainComplexityBounded (busyBeaver k) x with
  | top =>
    exact ⟨fun htop ↦ absurd (top_le_iff.mp htop) (EReal.coe_ne_top y),
      fun ⟨m, hm, _⟩ ↦ absurd hm (WithTop.not_top_le_coe m)⟩
  | coe m₀ =>
    rw [EReal.coe_le_coe_iff]
    refine ⟨fun hy ↦ ⟨m₀, le_rfl, hy⟩, fun ⟨m, hm, hy⟩ ↦ ?_⟩
    have hm_real : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (WithTop.coe_le_coe.mp hm)
    linarith

private noncomputable def modelInfCurve (g : Finset (List Bool) → ℝ) (x : List Bool) (k : ℕ) :
    EReal :=
  ⨅ S : {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k}, ((g S.1 : ℝ) : EReal)

private lemma modelInfCurve_zero (g : Finset (List Bool) → ℝ) (x : List Bool) :
    modelInfCurve g x 0 = ⊤ := by
  have : IsEmpty {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ 0} :=
    ⟨fun ⟨S, _, hk⟩ ↦ (Nat.not_lt.mpr hk) (plainComplexitySet_pos S)⟩
  exact iInf_of_empty _

private lemma modelInfCurve_le_of_mem (g : Finset (List Bool) → ℝ) {x : List Bool}
    {S : Finset (List Bool)} {k : ℕ} (hx : x ∈ S) (hk : plainComplexitySet S ≤ k) :
    modelInfCurve g x k ≤ ((g S : ℝ) : EReal) :=
  iInf_le (fun T : {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k} ↦
    ((g T.1 : ℝ) : EReal)) ⟨S, hx, hk⟩

private lemma antitone_modelInfCurve (g : Finset (List Bool) → ℝ) (x : List Bool) :
    Antitone (modelInfCurve g x) :=
  fun _ _ hk ↦ le_iInf fun ⟨_, hx, hS⟩ ↦ modelInfCurve_le_of_mem g hx (hS.trans hk)

private lemma exists_mem_eq_modelInfCurve {g : Finset (List Bool) → ℝ} {x : List Bool} {k : ℕ}
    (hfin : modelInfCurve g x k ≠ ⊤) :
    ∃ S : Finset (List Bool),
      x ∈ S ∧ plainComplexitySet S ≤ k ∧ modelInfCurve g x k = ((g S : ℝ) : EReal) := by
  have : Nonempty {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k} := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; exact hfin (iInf_of_empty _)
  have hsub : {S : Finset (List Bool) | x ∈ S ∧ plainComplexitySet S ≤ k}.Finite :=
    (finite_plainComplexitySet_le k).subset fun _ hS ↦ hS.2
  have : Finite {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k} := hsub.to_subtype
  obtain ⟨⟨S, hx, hk⟩, hmin⟩ := exists_eq_ciInf_of_finite
    (f := fun T : {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k} ↦
      ((g T.1 : ℝ) : EReal))
  exact ⟨S, hx, hk, hmin.symm⟩

private lemma mem_upperGraph_modelInfCurve_iff {g : Finset (List Bool) → ℝ} {x : List Bool}
    {k : ℕ} {y : ℝ} :
    (k, y) ∈ upperGraph (modelInfCurve g x) ↔
      ∃ S : Finset (List Bool), x ∈ S ∧ plainComplexitySet S ≤ k ∧ g S ≤ y := by
  rw [mem_upperGraph_iff]
  dsimp only
  refine ⟨fun hy ↦ ?_, fun ⟨S, hx, hk, hg⟩ ↦
    (modelInfCurve_le_of_mem g hx hk).trans (EReal.coe_le_coe_iff.mpr hg)⟩
  have hfin : modelInfCurve g x k ≠ ⊤ := fun htop ↦ EReal.coe_ne_top y (top_le_iff.mp (htop ▸ hy))
  obtain ⟨S, hx, hk, heq⟩ := exists_mem_eq_modelInfCurve hfin
  exact ⟨S, hx, hk, EReal.coe_le_coe_iff.mp (heq ▸ hy)⟩

/-- Kolmogorov's optimality-deficiency (two-part structure) curve
$k \mapsto \min_{S \ni x,\, C(S) \le k} \delta(x \mid S)$ (`EReal`-valued, equal to `⊤` when no
finite set containing `x` has plain complexity at most `k`). -/
noncomputable def optCurve (x : List Bool) (k : ℕ) : EReal :=
  ⨅ S : {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k},
    ((optDeficiency x S.1 : ℝ) : EReal)

lemma optCurve_def (x : List Bool) (k : ℕ) :
    optCurve x k =
      ⨅ S : {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k},
        ((optDeficiency x S.1 : ℝ) : EReal) := by rfl

/-- At `k = 0`, no finite set has plain complexity `≤ 0`, so
`Papers.«arxiv-2303.13185».optCurve x 0 = ⊤`. -/
@[simp, grind =]
theorem optCurve_zero (x : List Bool) : optCurve x 0 = ⊤ := modelInfCurve_zero (optDeficiency x) x

/-- Any finite model `S` with `x ∈ S` and `Papers.«arxiv-2303.13185».plainComplexitySet S ≤ k`
bounds `Papers.«arxiv-2303.13185».optCurve x k` above. -/
theorem optCurve_le_of_mem {x : List Bool} {S : Finset (List Bool)} {k : ℕ}
    (hx : x ∈ S) (hk : plainComplexitySet S ≤ k) :
    optCurve x k ≤ ((optDeficiency x S : ℝ) : EReal) :=
  modelInfCurve_le_of_mem (optDeficiency x) hx hk

/-- For every binary word `x`, `k ↦ Papers.«arxiv-2303.13185».optCurve x k` is antitone. -/
theorem antitone_optCurve (x : List Bool) : Antitone (optCurve x) :=
  antitone_modelInfCurve (optDeficiency x) x

/-- Finite-model attainment for `Papers.«arxiv-2303.13185».optCurve` whenever
`Papers.«arxiv-2303.13185».optCurve x k ≠ ⊤`. -/
theorem exists_mem_eq_optCurve {x : List Bool} {k : ℕ} (hfin : optCurve x k ≠ ⊤) :
    ∃ S : Finset (List Bool),
      x ∈ S ∧ plainComplexitySet S ≤ k ∧ optCurve x k = ((optDeficiency x S : ℝ) : EReal) :=
  exists_mem_eq_modelInfCurve hfin

/-- Epigraph membership bridge for `Papers.«arxiv-2303.13185».optCurve`. -/
theorem mem_upperGraph_optCurve_iff {x : List Bool} {k : ℕ} {y : ℝ} :
    (k, y) ∈ upperGraph (optCurve x) ↔
      ∃ S : Finset (List Bool), x ∈ S ∧ plainComplexitySet S ≤ k ∧ optDeficiency x S ≤ y :=
  mem_upperGraph_modelInfCurve_iff

/-- Kolmogorov's randomness-deficiency (stochasticity) curve
$k \mapsto \min_{S \ni x,\, C(S) \le k} d(x \mid S)$ (`EReal`-valued, equal to `⊤` when no finite
set containing `x` has plain complexity at most `k`). -/
noncomputable def stochCurve (x : List Bool) (k : ℕ) : EReal :=
  ⨅ S : {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k},
    ((randDeficiency x S.1 : ℝ) : EReal)

lemma stochCurve_def (x : List Bool) (k : ℕ) :
    stochCurve x k =
      ⨅ S : {S : Finset (List Bool) // x ∈ S ∧ plainComplexitySet S ≤ k},
        ((randDeficiency x S.1 : ℝ) : EReal) := by rfl

/-- At `k = 0`, no finite set has plain complexity `≤ 0`, so
`Papers.«arxiv-2303.13185».stochCurve x 0 = ⊤`. -/
@[simp, grind =]
theorem stochCurve_zero (x : List Bool) : stochCurve x 0 = ⊤ :=
  modelInfCurve_zero (randDeficiency x) x

/-- Any finite model `S` with `x ∈ S` and `Papers.«arxiv-2303.13185».plainComplexitySet S ≤ k`
bounds `Papers.«arxiv-2303.13185».stochCurve x k` above. -/
theorem stochCurve_le_of_mem {x : List Bool} {S : Finset (List Bool)} {k : ℕ}
    (hx : x ∈ S) (hk : plainComplexitySet S ≤ k) :
    stochCurve x k ≤ ((randDeficiency x S : ℝ) : EReal) :=
  modelInfCurve_le_of_mem (randDeficiency x) hx hk

/-- For every binary word `x`, `k ↦ Papers.«arxiv-2303.13185».stochCurve x k` is antitone. -/
theorem antitone_stochCurve (x : List Bool) : Antitone (stochCurve x) :=
  antitone_modelInfCurve (randDeficiency x) x

/-- Finite-model attainment for `Papers.«arxiv-2303.13185».stochCurve` whenever
`Papers.«arxiv-2303.13185».stochCurve x k ≠ ⊤`. -/
theorem exists_mem_eq_stochCurve {x : List Bool} {k : ℕ} (hfin : stochCurve x k ≠ ⊤) :
    ∃ S : Finset (List Bool),
      x ∈ S ∧ plainComplexitySet S ≤ k ∧ stochCurve x k = ((randDeficiency x S : ℝ) : EReal) :=
  exists_mem_eq_modelInfCurve hfin

/-- Epigraph membership bridge for `Papers.«arxiv-2303.13185».stochCurve`. -/
theorem mem_upperGraph_stochCurve_iff {x : List Bool} {k : ℕ} {y : ℝ} :
    (k, y) ∈ upperGraph (stochCurve x) ↔
      ∃ S : Finset (List Bool), x ∈ S ∧ plainComplexitySet S ≤ k ∧ randDeficiency x S ≤ y :=
  mem_upperGraph_modelInfCurve_iff

/-- Kolmogorov's discrete $(k, l)$-stochasticity curve
$k \mapsto \inf \{l \in \mathbb{N} \mid \mathrm{IsStochastic}(k, l, x)\}$ (`EReal`-valued, equal to
`⊤` when `x` is not $(k, l)$-stochastic for any `l : ℕ`). -/
noncomputable def stochNatCurve (x : List Bool) (k : ℕ) : EReal :=
  ⨅ l : {l : ℕ // IsStochastic k l x}, ((l : ℝ) : EReal)

lemma stochNatCurve_def (x : List Bool) (k : ℕ) :
    stochNatCurve x k = ⨅ l : {l : ℕ // IsStochastic k l x}, ((l : ℝ) : EReal) := by rfl

/-- At `k = 0`, `Papers.«arxiv-2303.13185».stochNatCurve x 0 = ⊤`. -/
@[simp, grind =]
theorem stochNatCurve_zero (x : List Bool) : stochNatCurve x 0 = ⊤ := by
  rw [stochNatCurve_def]
  have : IsEmpty {l : ℕ // IsStochastic 0 l x} := ⟨fun ⟨l, hl⟩ ↦ not_isStochastic_zero l x hl⟩
  exact iInf_of_empty _

/-- Any `l : ℕ` witnessing `Papers.«arxiv-2303.13185».IsStochastic k l x` bounds
`Papers.«arxiv-2303.13185».stochNatCurve x k` above by `(l : ℝ)`. -/
theorem stochNatCurve_le_of_isStochastic {x : List Bool} {k l : ℕ} (h : IsStochastic k l x) :
    stochNatCurve x k ≤ ((l : ℝ) : EReal) :=
  iInf_le (fun m : {l : ℕ // IsStochastic k l x} ↦ ((m.1 : ℝ) : EReal)) ⟨l, h⟩

/-- For every binary word `x`, `k ↦ Papers.«arxiv-2303.13185».stochNatCurve x k` is antitone. -/
theorem antitone_stochNatCurve (x : List Bool) : Antitone (stochNatCurve x) :=
  fun _ _ hk ↦ le_iInf fun ⟨_, hl⟩ ↦ stochNatCurve_le_of_isStochastic (hl.mono hk le_rfl)

/-- Epigraph membership bridge for `Papers.«arxiv-2303.13185».stochNatCurve`. -/
theorem mem_upperGraph_stochNatCurve_iff {x : List Bool} {k : ℕ} {y : ℝ} :
    (k, y) ∈ upperGraph (stochNatCurve x) ↔ ∃ l : ℕ, IsStochastic k l x ∧ (l : ℝ) ≤ y := by
  rw [mem_upperGraph_iff]
  dsimp only
  refine ⟨fun hy ↦ ?_, fun ⟨l, hl, hly⟩ ↦
    (stochNatCurve_le_of_isStochastic hl).trans (EReal.coe_le_coe_iff.mpr hly)⟩
  have hex : ∃ l : ℕ, IsStochastic k l x := by
    by_contra hno; push Not at hno
    have : IsEmpty {l : ℕ // IsStochastic k l x} := ⟨fun ⟨l, hl⟩ ↦ hno l hl⟩
    rw [stochNatCurve_def, iInf_of_empty] at hy
    exact EReal.coe_ne_top y (top_le_iff.mp hy)
  classical
  have hle_iInf : ((Nat.find hex : ℝ) : EReal) ≤ stochNatCurve x k :=
    le_iInf fun ⟨_, hl⟩ ↦ EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr (Nat.find_min' hex hl))
  exact ⟨Nat.find hex, Nat.find_spec hex, EReal.coe_le_coe_iff.mp (hle_iInf.trans hy)⟩

/-- `Papers.«arxiv-2303.13185».upperGraph (Papers.«arxiv-2303.13185».stochNatCurve x)` is a
subset of `Papers.«arxiv-2303.13185».upperGraph (Papers.«arxiv-2303.13185».stochCurve x)` for
every `x`. -/
theorem upperGraph_stochNatCurve_subset (x : List Bool) :
    upperGraph (stochNatCurve x) ⊆ upperGraph (stochCurve x) := by
  rintro ⟨k, y⟩ hp
  obtain ⟨l, hl, hly⟩ := mem_upperGraph_stochNatCurve_iff.mp hp
  obtain ⟨S, hxS, hSk, hrd⟩ := isStochastic_iff.mp hl
  exact mem_upperGraph_stochCurve_iff.mpr ⟨S, hxS, hSk, hrd.trans hly⟩

/-- Uniform $O(1)$-neighborhood equivalence between the continuous randomness-deficiency epigraph
`Papers.«arxiv-2303.13185».upperGraph (Papers.«arxiv-2303.13185».stochCurve x)` and the
discrete $(k, l)$-stochasticity epigraph
`Papers.«arxiv-2303.13185».upperGraph (Papers.«arxiv-2303.13185».stochNatCurve x)`. -/
theorem exists_stochCurve_stochNatCurve_equiv :
    ∃ c : ℕ, ∀ x : List Bool,
      IsWithinNeighborhood (c : ℝ) (upperGraph (stochCurve x)) (upperGraph (stochNatCurve x)) ∧
      IsWithinNeighborhood (c : ℝ) (upperGraph (stochNatCurve x)) (upperGraph (stochCurve x)) := by
  obtain ⟨c_neg, hc_neg⟩ := exists_neg_le_randDeficiency
  refine ⟨c_neg + 1, fun x ↦ ⟨?_, IsWithinNeighborhood.of_subset (Nat.cast_nonneg _)
    (upperGraph_stochNatCurve_subset x)⟩⟩
  rintro ⟨k, y⟩ hp
  obtain ⟨S, hxS, hSk, hrd⟩ := mem_upperGraph_stochCurve_iff.mp hp
  have hy_lb : -(c_neg : ℝ) ≤ y := (hc_neg S x hxS).trans hrd
  set l := Nat.ceil (max y 0)
  have hl_stoch : IsStochastic k l x :=
    isStochastic_iff.mpr ⟨S, hxS, hSk, (hrd.trans (le_max_left y 0)).trans (Nat.le_ceil _)⟩
  have hl_lt : (l : ℝ) < max y 0 + 1 := Nat.ceil_lt_add_one (le_max_right y 0)
  have hl_ub : (l : ℝ) ≤ y + ((c_neg + 1 : ℕ) : ℝ) := by
    push_cast
    rcases le_total 0 y with hy0 | hy0
    · rw [max_eq_left hy0] at hl_lt; linarith
    · rw [max_eq_right hy0] at hl_lt; linarith
  exact mem_upperGraph_shift_of_le (Nat.cast_nonneg _)
    (by rw [sub_self, abs_zero]; exact Nat.cast_nonneg _)
    (stochNatCurve_le_of_isStochastic hl_stoch) hl_ub

/-- Gács–Tromp–Vitányi sublevel tail upper-graph (Endnote 13): the set of plane points `(k, y)`
lying above `(m - ⌊log₂ N_after(m, x)⌋, m - C(x))` for some complexity bound `m ≥ C(x)`. -/
def enumUpperGraph (x : List Bool) : Set (ℕ × ℝ) :=
  {p | ∃ m : ℕ, plainComplexity x ≤ m ∧
    m - Nat.log2 (plainSublevelTail m x) ≤ p.1 ∧
    (m : ℝ) - (plainComplexity x : ℝ) ≤ p.2}

lemma enumUpperGraph_def (x : List Bool) :
    enumUpperGraph x =
      {p | ∃ m : ℕ, plainComplexity x ≤ m ∧
        m - Nat.log2 (plainSublevelTail m x) ≤ p.1 ∧
        (m : ℝ) - (plainComplexity x : ℝ) ≤ p.2} := by rfl

@[simp, grind =]
lemma mem_enumUpperGraph_iff {x : List Bool} {p : ℕ × ℝ} :
    p ∈ enumUpperGraph x ↔
      ∃ m : ℕ, plainComplexity x ≤ m ∧
        m - Nat.log2 (plainSublevelTail m x) ≤ p.1 ∧
        (m : ℝ) - (plainComplexity x : ℝ) ≤ p.2 := Iff.rfl

private lemma exists_enumUpperGraph_to_optCurve :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      IsWithinNeighborhood ((c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ))
        (enumUpperGraph x) (upperGraph (optCurve x)) := by
  obtain ⟨a₁, a₀, ha⟩ := exists_finset_of_plainSublevelTail
  obtain ⟨c_lvl, hc_lvl⟩ := plainComplexitySet_stringsOfLength_le
  let C₁ := a₁ + 1
  let C₀ := a₀ + c_lvl
  refine ⟨C₁, C₀, fun n x hxlen ⟨k, y⟩ hp ↦ ?_⟩
  let r : ℝ := (C₁ : ℝ) * Real.logb 2 (n + 2) + (C₀ : ℝ)
  have hlog_nn := logb_two_add_two_nonneg n
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  obtain ⟨m, hxm, hmk, hmy⟩ := mem_enumUpperGraph_iff.mp hp
  by_cases hmn : m ≤ n
  · obtain ⟨S, hxS, -, hS_comp, -, -, hS_def⟩ := ha n x hxlen m hxm hmn
    set k' := max k (plainComplexitySet S)
    have hk_hi : k' ≤ k + (a₁ * Nat.log2 (n + 2) + a₀) := by dsimp only [k']; omega
    have hΔ_le : ((a₁ * Nat.log2 (n + 2) + a₀ : ℕ) : ℝ) ≤ r :=
      cast_log2_linear_le_logb (Nat.le_add_right a₁ 1) (Nat.le_add_right a₀ c_lvl)
    have hmono := logb_linear_mono (n := n) (Nat.le_add_right a₁ 1) (Nat.le_add_right a₀ c_lvl)
    exact mem_upperGraph_shift_of_le hr_nn
      (abs_natCast_sub_le_of_le_add (le_max_left _ _) hk_hi hΔ_le)
      (optCurve_le_of_mem hxS (le_max_right _ _)) (by dsimp only [r]; linarith)
  · have hnm : n ≤ m := by omega
    have hxS : x ∈ stringsOfLength n := mem_stringsOfLength.mpr hxlen
    have hS_comp : plainComplexitySet (stringsOfLength n) ≤ 1 * Nat.log2 (n + 2) + c_lvl := by
      have h1 := hc_lvl n; have h2 := log2_mono (Nat.le_add_right n 2); omega
    set k' := max k (plainComplexitySet (stringsOfLength n))
    have hk_hi : k' ≤ k + (1 * Nat.log2 (n + 2) + c_lvl) := by dsimp only [k']; omega
    have hΔ_le : ((1 * Nat.log2 (n + 2) + c_lvl : ℕ) : ℝ) ≤ r :=
      cast_log2_linear_le_logb (Nat.le_add_left 1 a₁) (Nat.le_add_left c_lvl a₀)
    have hS_real : (plainComplexitySet (stringsOfLength n) : ℝ) ≤ r :=
      (Nat.cast_le.mpr hS_comp).trans hΔ_le
    have hnm_real : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    have hdef : optDeficiency x (stringsOfLength n) ≤ y + r := by
      rw [optDeficiency_def, card_stringsOfLength, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one]
      linarith
    exact mem_upperGraph_shift_of_le hr_nn
      (abs_natCast_sub_le_of_le_add (le_max_left _ _) hk_hi hΔ_le)
      (optCurve_le_of_mem hxS (le_max_right _ _)) hdef

private lemma exists_optCurve_to_enumUpperGraph :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      IsWithinNeighborhood ((c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ))
        (upperGraph (optCurve x)) (enumUpperGraph x) := by
  obtain ⟨l₁, l₀, hlvl⟩ := exists_level_model_of_finset
  obtain ⟨b₁, b₀, hb_bb⟩ := plainComplexityBounded_busyBeaver_le_of_finset
  obtain ⟨t₁, t₀, ht_tail⟩ := sub_log2_plainSublevelTail_le_of_plainComplexityBounded_busyBeaver
  obtain ⟨d₁, d₀, hd_neg⟩ := exists_neg_le_optDeficiency
  obtain ⟨c_len, hc_len⟩ := plainComplexity_le_length
  let A_lin := l₁ + b₁ + 2
  let B_lin := c_len + l₀ + b₀ + 2 * (l₁ + b₁) + 2
  let C₁ := l₁ + b₁ + t₁ + d₁
  let C₀ := l₀ + b₀ + t₀ + t₁ * (A_lin + B_lin) + d₀ + 1
  refine ⟨C₁, C₀, fun n x hxlen ⟨k, y⟩ hp ↦ ?_⟩
  let r : ℝ := (C₁ : ℝ) * Real.logb 2 (n + 2) + (C₀ : ℝ)
  have hr_nn : 0 ≤ r := by
    have := logb_two_add_two_nonneg n; dsimp only [r]; positivity
  obtain ⟨S, hxS, hSk, hSy⟩ := mem_upperGraph_optCurve_iff.mp hp
  obtain ⟨S₀, hxS₀, hS₀_sub, hS₀_comp, hS₀_def⟩ := hlvl n x hxlen S hxS
  by_cases hk_small : k ≤ n + c_len
  · set k₀ := plainComplexitySet S₀
    set m := k₀ + Nat.clog 2 S₀.card + b₁ * Nat.log2 (n + 2) + b₀
    have hbb := hb_bb n x hxlen k₀ S₀ hxS₀ le_rfl
    have hxm : plainComplexity x ≤ m :=
      Nat.cast_le.mp ((plainComplexity_le_plainComplexityBounded _ x).trans hbb)
    have htail := ht_tail x (k₀ + b₁ * Nat.log2 (n + 2) + b₀) m hbb
    have hclog_le : Nat.clog 2 S₀.card ≤ n := by
      have hcard : S₀.card ≤ 2 ^ n :=
        (Finset.card_le_card hS₀_sub).trans_eq (card_stringsOfLength n)
      simpa [Nat.clog_pow 2 n (by decide)] using Nat.clog_mono_right 2 hcard
    have hm_lin : m + 2 ≤ A_lin * n + B_lin := by
      have hlog_self : Nat.log2 (n + 2) ≤ n + 2 := by
        rw [Nat.log2_eq_log_two]; exact Nat.log_le_self 2 (n + 2)
      have hk₀_le : k₀ ≤ k + l₁ * Nat.log2 (n + 2) + l₀ := by dsimp only [k₀]; omega
      have hmul_lb : (l₁ + b₁) * Nat.log2 (n + 2) ≤ (l₁ + b₁) * n + 2 * (l₁ + b₁) := by nlinarith
      dsimp only [m, A_lin, B_lin]; nlinarith
    have hlog_m := log2_le_of_le_linear hm_lin
    set Δ := (l₁ + b₁ + t₁) * Nat.log2 (n + 2) + (l₀ + b₀ + t₀ + t₁ * (A_lin + B_lin))
    have hms_le : m - Nat.log2 (plainSublevelTail m x) ≤ k + Δ := by
      have hk₀_le : k₀ ≤ k + l₁ * Nat.log2 (n + 2) + l₀ := by dsimp only [k₀]; omega
      have ht_mul : t₁ * Nat.log2 (m + 2) ≤
          t₁ * Nat.log2 (n + 2) + t₁ * (A_lin + B_lin) := by nlinarith
      have hring : l₁ * Nat.log2 (n + 2) + b₁ * Nat.log2 (n + 2) + t₁ * Nat.log2 (n + 2) =
          (l₁ + b₁ + t₁) * Nat.log2 (n + 2) := by ring
      dsimp only [Δ]; omega
    set k' := max k (m - Nat.log2 (plainSublevelTail m x))
    set v : ℝ := (m : ℝ) - (plainComplexity x : ℝ)
    have hk_hi : k' ≤ k + Δ := by dsimp only [k']; omega
    have hΔ_le : (Δ : ℝ) ≤ r :=
      cast_log2_linear_le_logb (by dsimp only [C₁]; omega) (by dsimp only [C₀]; omega)
    have hv_ub : v ≤ y + r := by
      have hclog_real := nat_clog_two_le_logb_add_one (Finset.card_pos.mpr ⟨x, hxS₀⟩)
      have hb_le := cast_log2_linear_le_logb (a₁ := b₁) (a₀ := b₀ + 1) (c₁ := b₁) (c₀ := b₀ + 1)
        (n := n) le_rfl le_rfl
      have hmono := logb_linear_mono (a₁ := l₁ + b₁) (a₀ := l₀ + b₀ + 1) (c₁ := C₁) (c₀ := C₀)
        (n := n) (by dsimp only [C₁]; omega) (by dsimp only [C₀]; omega)
      have hm_eq : (m : ℝ) = (plainComplexitySet S₀ : ℝ) + (Nat.clog 2 S₀.card : ℝ) +
          (b₁ : ℝ) * (Nat.log2 (n + 2) : ℝ) + (b₀ : ℝ) := by dsimp only [m, k₀]; push_cast; ring
      rw [optDeficiency_def] at hS₀_def
      dsimp only [v, r]; rw [hm_eq]
      push_cast at hb_le hmono
      linarith
    exact ⟨(k', max y v), mem_enumUpperGraph_iff.mpr ⟨m, hxm, le_max_right _ _, le_max_right _ _⟩,
      abs_natCast_sub_le_of_le_add (le_max_left _ _) hk_hi hΔ_le, abs_sub_max_le hr_nn hv_ub⟩
  · have hcx_le : plainComplexity x ≤ k := by have := hc_len x; omega
    have hneg := hd_neg n S₀ x hxS₀ hS₀_sub
    have hmono := logb_linear_mono (a₁ := l₁ + d₁) (a₀ := l₀ + d₀) (c₁ := C₁) (c₀ := C₀)
      (n := n) (by dsimp only [C₁]; omega) (by dsimp only [C₀]; omega)
    have h0_ub : (0 : ℝ) ≤ y + r := by
      dsimp only [r]; push_cast at hmono; linarith
    exact ⟨(k, max y 0), mem_enumUpperGraph_iff.mpr
      ⟨plainComplexity x, le_rfl, (Nat.sub_le _ _).trans hcx_le, by simp⟩,
      by simpa using hr_nn, abs_sub_max_le hr_nn h0_ub⟩

/-- Shifted Gács–Tromp–Vitányi sublevel tail upper-graph (Endnote 13 in optimality-deficiency
coordinates): `enumUpperGraph x` places `(m - s, m - C(x))` at `(m - s, (m - s) + s - C(x))` to
match `optCurve`, whereas the literal Endnote 13 formula `(m - s, s)` (`literalEnumUpperGraph`)
uses unshifted structure-function coordinates. -/
theorem exists_enumUpperGraph_optCurve_equiv :
    ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      let r : ℝ := (c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ)
      IsWithinNeighborhood r (enumUpperGraph x) (upperGraph (optCurve x)) ∧
      IsWithinNeighborhood r (upperGraph (optCurve x)) (enumUpperGraph x) := by
  obtain ⟨a₁, a₀, ha⟩ := exists_enumUpperGraph_to_optCurve
  obtain ⟨b₁, b₀, hb⟩ := exists_optCurve_to_enumUpperGraph
  refine ⟨a₁ + b₁, a₀ + b₀, fun n x hxlen ↦
    ⟨(ha n x hxlen).mono (logb_linear_mono (Nat.le_add_right a₁ b₁) (Nat.le_add_right a₀ b₀)),
     (hb n x hxlen).mono (logb_linear_mono (Nat.le_add_left b₁ a₁) (Nat.le_add_left b₀ a₀))⟩⟩

/-- Literal Endnote 13 Gács–Tromp–Vitányi sublevel tail upper-graph: the set of plane points
`(k, y)` lying above `(m - ⌊log₂ N_after(m, x)⌋, ⌊log₂ N_after(m, x)⌋)` for `m ≥ C(x)`.
These are structure-function `(k, H_k(x))` coordinates rather than optimality-deficiency
`(k, k + H_k(x) - C(x))` coordinates (`enumUpperGraph`). -/
def literalEnumUpperGraph (x : List Bool) : Set (ℕ × ℝ) :=
  {p | ∃ m : ℕ, plainComplexity x ≤ m ∧
    m - Nat.log2 (plainSublevelTail m x) ≤ p.1 ∧
    (Nat.log2 (plainSublevelTail m x) : ℝ) ≤ p.2}

lemma literalEnumUpperGraph_def (x : List Bool) :
    literalEnumUpperGraph x =
      {p | ∃ m : ℕ, plainComplexity x ≤ m ∧
        m - Nat.log2 (plainSublevelTail m x) ≤ p.1 ∧
        (Nat.log2 (plainSublevelTail m x) : ℝ) ≤ p.2} := by rfl

@[simp, grind =]
lemma mem_literalEnumUpperGraph_iff {x : List Bool} {p : ℕ × ℝ} :
    p ∈ literalEnumUpperGraph x ↔
      ∃ m : ℕ, plainComplexity x ≤ m ∧
        m - Nat.log2 (plainSublevelTail m x) ≤ p.1 ∧
        (Nat.log2 (plainSublevelTail m x) : ℝ) ≤ p.2 := Iff.rfl

/-- Quantitative linear separation on incompressible `n`-bit strings between
`upperGraph (optCurve x)` and the literal Endnote 13 `(m - s, s)` upper-graph
`literalEnumUpperGraph x`. -/
theorem exists_incompressible_literalEnumUpperGraph_linear_gap :
    ∃ c : ℕ, ∀ n : ℕ, ∃ x ∈ stringsOfLength n,
      let k₀ := plainComplexitySet (stringsOfLength n)
      k₀ ≤ Nat.log2 n + c ∧
      (k₀, (k₀ : ℝ)) ∈ upperGraph (optCurve x) ∧
      ∀ q ∈ literalEnumUpperGraph x,
        ((n : ℝ) - 2 * (Nat.log2 n : ℝ) - 2 * (c : ℝ)) / 2 ≤
          max |(k₀ : ℝ) - (q.1 : ℝ)| |(k₀ : ℝ) - q.2| := by
  obtain ⟨c_lvl, hc_lvl⟩ := plainComplexitySet_stringsOfLength_le
  refine ⟨c_lvl, fun n ↦ ?_⟩
  obtain ⟨x, hxlen, hcomp⟩ := exists_length_eq_and_le_plainComplexity n
  have hx_mem : x ∈ stringsOfLength n := mem_stringsOfLength.mpr hxlen
  set k₀ := plainComplexitySet (stringsOfLength n)
  have hk₀_le : k₀ ≤ Nat.log2 n + c_lvl := hc_lvl n
  have hopt_mem : (k₀, (k₀ : ℝ)) ∈ upperGraph (optCurve x) := by
    refine mem_upperGraph_optCurve_iff.mpr ⟨stringsOfLength n, hx_mem, le_rfl, ?_⟩
    rw [optDeficiency_def, card_stringsOfLength, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
    have hcomp_real : (n : ℝ) ≤ (plainComplexity x : ℝ) := Nat.cast_le.mpr hcomp
    linarith
  refine ⟨x, hx_mem, hk₀_le, hopt_mem, fun q hq ↦ ?_⟩
  obtain ⟨m, hxm, hq₁, hq₂⟩ := mem_literalEnumUpperGraph_iff.mp hq
  have hs_le_m : Nat.log2 (plainSublevelTail m x) ≤ m := log2_plainSublevelTail_le m x
  have hn_le_q : (n : ℝ) ≤ (q.1 : ℝ) + q.2 := by
    have h1 : ((m - Nat.log2 (plainSublevelTail m x) : ℕ) : ℝ) ≤ (q.1 : ℝ) :=
      Nat.cast_le.mpr hq₁
    have hsum : ((m - Nat.log2 (plainSublevelTail m x) : ℕ) : ℝ) +
        (Nat.log2 (plainSublevelTail m x) : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hs_le_m
    have hnm : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hcomp.trans hxm)
    linarith
  have hk₀_real : (k₀ : ℝ) ≤ (Nat.log2 n : ℝ) + (c_lvl : ℝ) := by exact_mod_cast hk₀_le
  have h1 : (q.1 : ℝ) - (k₀ : ℝ) ≤ |(k₀ : ℝ) - (q.1 : ℝ)| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have h2 : q.2 - (k₀ : ℝ) ≤ |(k₀ : ℝ) - q.2| := by
    rw [abs_sub_comm]; exact le_abs_self _
  have hm1 := le_max_left |(k₀ : ℝ) - (q.1 : ℝ)| |(k₀ : ℝ) - q.2|
  have hm2 := le_max_right |(k₀ : ℝ) - (q.1 : ℝ)| |(k₀ : ℝ) - q.2|
  linarith

/-- Refutation of global $O(\log n)$-neighborhood covering of `upperGraph (optCurve x)` by
`literalEnumUpperGraph x` (literal Endnote 13 `(m - s, s)` without shifting `s` to `m - C(x)`). -/
theorem not_global_optCurve_literalEnumUpperGraph_equiv :
    ¬ ∃ c₁ c₀ : ℕ, ∀ (n : ℕ) (x : List Bool), x.length = n →
      IsWithinNeighborhood ((c₁ : ℝ) * Real.logb 2 (n + 2) + (c₀ : ℝ))
        (upperGraph (optCurve x)) (literalEnumUpperGraph x) := by
  rintro ⟨c₁, c₀, hcov⟩
  obtain ⟨c, hgap⟩ := exists_incompressible_literalEnumUpperGraph_linear_gap
  let M := 2 * c₁ + 2 * c₀ + 2 * c + 6
  let K := 3 * M
  have hstrict_cube : 2 * c₁ * (K + 1) + 2 * c₀ + 2 * K + 2 * c < (M + 1) * (M + 1) * (M + 1) := by
    dsimp only [K, M]; nlinarith
  generalize hn_def : 2 ^ K = n
  have hpowM : M + 1 ≤ 2 ^ M := Nat.lt_two_pow_self
  have hpowK : (M + 1) * (M + 1) * (M + 1) ≤ n := by
    rw [← hn_def, show K = M + M + M by dsimp only [K]; omega, Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hpowM hpowM) hpowM
  have hlog2_n : Nat.log2 n = K := by
    rw [← hn_def, Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]
  have hK_pos : 1 ≤ K := by dsimp only [K, M]; omega
  have hn2_le : ((n : ℝ) + 2) ≤ (2 : ℝ) ^ (K + 1) := by
    have h2 : 2 ≤ 2 ^ K :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hK_pos)
    have hnat : n + 2 ≤ 2 ^ (K + 1) := by rw [← hn_def, Nat.pow_succ]; omega
    exact_mod_cast hnat
  have hlogb_le : Real.logb 2 ((n : ℝ) + 2) ≤ (K : ℝ) + 1 := by
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hn2_le
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_add,
      Nat.cast_one] at hlog
  have hmul_c1 := mul_le_mul_of_nonneg_left hlogb_le (Nat.cast_nonneg c₁)
  have hreal_strict : 2 * (c₁ : ℝ) * ((K : ℝ) + 1) + 2 * (c₀ : ℝ) + 2 * (K : ℝ) + 2 * (c : ℝ) <
      (n : ℝ) := by exact_mod_cast (hstrict_cube.trans_le hpowK)
  obtain ⟨x, hx_mem, -, hopt_mem, hdist⟩ := hgap n
  obtain ⟨q, hq_mem, hq₁, hq₂⟩ :=
    hcov n x (mem_stringsOfLength.mp hx_mem) (plainComplexitySet (stringsOfLength n), _) hopt_mem
  have hlb := hdist q hq_mem
  rw [hlog2_n] at hlb
  linarith [max_le hq₁ hq₂]

end CanonicalCurves
end Papers.arxiv_2303_13185

end
