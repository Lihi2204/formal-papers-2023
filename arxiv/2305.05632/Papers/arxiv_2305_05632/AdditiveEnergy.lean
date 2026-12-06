module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, Zoltán Lóránt Nagy,
   "Avoiding intersections of given size in finite affine spaces AG(n,2)", arXiv:2305.05632v3,
   https://arxiv.org/abs/2305.05632, DOI: https://doi.org/10.1016/j.jcta.2024.105959. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy
public import Papers.arxiv_2305_05632.Defs
public import Papers.arxiv_2305_05632.HypercubeCuts
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_05632.SmallCases

/-!
# Additive Energy, $[2, 3]$-Flats, and Upper Bounds via Hypercube Cuts

This module formalizes the additive-energy identity, the equality characterization $E(S) = |S|^3$
if and only if $S$ is a flat (with $|S|$ a power of $2$), the $[2, 3]$-flat count identity, the
rich-difference bound via disjoint-union hypercube cuts, and the main additive-energy upper bound
in Section 5 (`3power2_flats_section` / `energy_bound_section`) of `arXiv:2305.05632v3` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_05632.addEnergy_eq_card_sq_add_four_sum`:
  $E(S) = |S|^2 + 4 \sum_{v \ne 0} p_v^2$.
* `Papers.arxiv_2305_05632.addEnergy_le_card_pow_three`: $E(S) \le |S|^3$.
* `Papers.arxiv_2305_05632.six_mul_flatCount_two_three_add_addEnergy`,
  `Papers.arxiv_2305_05632.flatCount_two_three_eq`: $F_{2, 3}(S) = \frac{1}{6}(|S|^3 - E(S))$.
* `Papers.arxiv_2305_05632.addEnergy_eq_card_pow_three_iff`,
  `Papers.arxiv_2305_05632.exists_card_eq_two_pow_of_addEnergy_eq`:
  for nonempty $S \subseteq \mathbb{F}_2^n$, $E(S) = |S|^3$ iff $S$ is a $d$-flat, and hence
  $|S| = 2^d$.
* `Papers.arxiv_2305_05632.manyrichdiff`, `Papers.arxiv_2305_05632.manyrichdiff_real`:
  upper bound on the number of differences $v \ne 0$ with $p_v \ge c$ via `cutcrossing_edges_2`.
* `Papers.arxiv_2305_05632.energybound`: $E(S) \le m^3 - m^{2 + \alpha - \varepsilon}$ for
  sufficiently large $m \in [2^k, 2^{k + 1}]$ satisfying
  $r_{2^{\lceil (\alpha + \varepsilon) k \rceil}}(m) \ge 2^{\alpha k}$.

## Source correspondence

* Section 5 additive energy formula and equality characterization
  (`main.tex`, lines 649–653, 673–681):
  `addEnergy_eq_card_sq_add_four_sum`, `addEnergy_le_card_pow_three`,
  `addEnergy_eq_card_pow_three_iff`, `exists_card_eq_two_pow_of_addEnergy_eq`.
* Lemma 5.4 (`23flats_energy`, `main.tex`, lines 685–690):
  `six_mul_flatCount_two_three_add_addEnergy`, `flatCount_two_three_eq`.
* Proposition 5.11 (`manyrichdiff`, `main.tex`, lines 793–811):
  `manyrichdiff`, `manyrichdiff_real`.
* Proposition 5.2 (`energybound`, `main.tex`, lines 663–665, 826–871):
  `energybound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_05632

/-! ### Characteristic-$2$ Helpers -/

private theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with
  | 0 => .inl rfl
  | 1 => .inr rfl

private theorem char2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = (0 : ZMod 2) • x := by rw [show (1 : ZMod 2) + 1 = 0 by decide]
    _ = 0 := zero_smul _ x

private theorem char2_sub_eq_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x y : V) :
    x - y = x + y := by
  rw [sub_eq_add_neg, (eq_neg_iff_add_eq_zero.mpr (char2_add_self y)).symm]

private theorem char2_add_eq_zero_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} : x + y = 0 ↔ x = y := by
  rw [← char2_sub_eq_add, sub_eq_zero]

private theorem mem_span_singleton_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v y : V} : y ∈ Submodule.span (ZMod 2) ({v} : Set V) ↔ y = 0 ∨ y = v := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rcases zmod2_cases c with rfl | rfl
    · exact .inl (zero_smul _ _)
    · exact .inr (one_smul _ _)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private theorem mem_cosetFlat_span_singleton {n : ℕ} {v x y : Fin n → ZMod 2} :
    y ∈ cosetFlat (Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2))) x ↔
      y = x ∨ y = x + v := by
  rw [mem_cosetFlat_iff, mem_span_singleton_zmod2, char2_sub_eq_add]
  constructor
  · rintro (h | h)
    · left; calc y = (y + x) + x := by rw [add_assoc, char2_add_self, add_zero]
        _ = x := by rw [h, zero_add]
    · right; calc y = (y + x) + x := by rw [add_assoc, char2_add_self, add_zero]
        _ = v + x := by rw [h]
        _ = x + v := add_comm _ _
  · rintro (rfl | rfl)
    · left; exact char2_add_self y
    · right; calc (x + v) + x = (x + x) + v := by abel
        _ = v := by rw [char2_add_self, zero_add]

/-! ### Additive Energy Formula and $[2, 3]$-Flat Count -/

/-- For any $S \subseteq \mathbb{F}_2^n$, the additive energy satisfies
$E(S) = |S|^2 + 4 \sum_{v \ne 0} p_v^2$. -/
theorem addEnergy_eq_card_sq_add_four_sum {n : ℕ} (S : Finset (Fin n → ZMod 2)) :
    Finset.addEnergy S S =
      S.card ^ 2 + 4 * ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), diffPairCount S v ^ 2 := by
  classical
  rw [Finset.addEnergy_eq_sum_sq (s := S) (t := S)]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n → ZMod 2))]
  have hzero :
      ((S ×ˢ S).filter fun xy ↦ xy.1 + xy.2 = (0 : Fin n → ZMod 2)).card = S.card := by
    refine Finset.card_bij (fun xy _ ↦ xy.1) (fun xy hxy ↦ ?_) (fun xy₁ h₁ xy₂ h₂ heq ↦ ?_)
      (fun x hx ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_product] at hxy
      exact hxy.1.1
    · rw [Finset.mem_filter] at h₁ h₂
      have h12 : xy₁.1 = xy₁.2 := char2_add_eq_zero_iff.mp h₁.2
      have h22 : xy₂.1 = xy₂.2 := char2_add_eq_zero_iff.mp h₂.2
      exact Prod.ext heq (h12.symm.trans (heq.trans h22))
    · refine ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, char2_add_self x⟩,
        rfl⟩
  have hnz : ∀ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
      ((S ×ˢ S).filter fun xy ↦ xy.1 + xy.2 = v).card ^ 2 = 4 * diffPairCount S v ^ 2 := by
    intro v hv
    have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
    have hcard : ((S ×ˢ S).filter fun xy ↦ xy.1 + xy.2 = v).card = 2 * diffPairCount S v := by
      rw [two_mul_diffPairCount_eq S hv0]
      refine Finset.card_bij (fun xy _ ↦ xy.1) (fun xy hxy ↦ ?_) (fun xy₁ h₁ xy₂ h₂ heq ↦ ?_)
        (fun x hx ↦ ?_)
      · rw [Finset.mem_filter, Finset.mem_product] at hxy
        rw [Finset.mem_filter]
        refine ⟨hxy.1.1, ?_⟩
        have hx2 : xy.1 + v = xy.2 := by
          calc xy.1 + v = xy.1 + (xy.1 + xy.2) := by rw [hxy.2]
            _ = (xy.1 + xy.1) + xy.2 := by abel
            _ = xy.2 := by rw [char2_add_self, zero_add]
        rw [hx2]
        exact hxy.1.2
      · rw [Finset.mem_filter] at h₁ h₂
        have hy1 : xy₁.2 = xy₁.1 + v := by
          calc xy₁.2 = (xy₁.1 + xy₁.1) + xy₁.2 := by rw [char2_add_self, zero_add]
            _ = xy₁.1 + (xy₁.1 + xy₁.2) := by abel
            _ = xy₁.1 + v := by rw [h₁.2]
        have hy2 : xy₂.2 = xy₂.1 + v := by
          calc xy₂.2 = (xy₂.1 + xy₂.1) + xy₂.2 := by rw [char2_add_self, zero_add]
            _ = xy₂.1 + (xy₂.1 + xy₂.2) := by abel
            _ = xy₂.1 + v := by rw [h₂.2]
        exact Prod.ext heq (hy1.trans (by rw [heq, hy2]))
      · rw [Finset.mem_filter] at hx
        refine ⟨(x, x + v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.1, hx.2⟩, ?_⟩, rfl⟩
        calc x + (x + v) = (x + x) + v := by abel
          _ = v := by rw [char2_add_self, zero_add]
    rw [hcard]; ring
  rw [hzero, Finset.sum_congr rfl hnz, ← Finset.mul_sum]

/-- Trivial cubic upper bound $E(S) \le |S|^3$ on additive energy in $\mathbb{F}_2^n$. -/
theorem addEnergy_le_card_pow_three {n : ℕ} (S : Finset (Fin n → ZMod 2)) :
    Finset.addEnergy S S ≤ S.card ^ 3 := by
  rw [addEnergy_eq_card_sq_add_four_sum]
  have hsum_le :
      4 * ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), diffPairCount S v ^ 2 ≤
        2 * S.card * ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), diffPairCount S v := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have h2 := two_mul_diffPairCount_le_card S v
    nlinarith
  rw [sum_diffPairCount_eq_choose] at hsum_le
  have h2choose : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
    rw [Nat.choose_two_right]
    rcases Nat.even_or_odd' S.card with ⟨k, hk | hk⟩ <;> rw [hk]
    · have : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
      omega
    · have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by simp; ring
      omega
  have hbound : 4 * ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), diffPairCount S v ^ 2 ≤
      S.card ^ 2 * (S.card - 1) := by
    calc 4 * ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), diffPairCount S v ^ 2
        ≤ S.card * (2 * S.card.choose 2) := by linarith
      _ = S.card * (S.card * (S.card - 1)) := by rw [h2choose]
      _ = S.card ^ 2 * (S.card - 1) := by ring
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hsum0 : 4 * ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), diffPairCount S v ^ 2 = 0 := by
      rw [h0] at hbound
      omega
    rw [h0, hsum0]
    norm_num
  · have hcube : S.card ^ 2 + S.card ^ 2 * (S.card - 1) = S.card ^ 3 := by
      calc S.card ^ 2 + S.card ^ 2 * (S.card - 1)
          = S.card ^ 2 * (1 + (S.card - 1)) := by ring
        _ = S.card ^ 2 * S.card := by rw [Nat.add_sub_cancel' hpos]
        _ = S.card ^ 3 := by ring
    omega

private theorem finrank_span_pair_of_notMem {n : ℕ} {v w : Fin n → ZMod 2}
    (hv : v ≠ 0) (hw : w ∉ Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2))) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v, w} : Set (Fin n → ZMod 2))) = 2 := by
  have hw0 : w ≠ 0 := fun h0 ↦ hw (h0 ▸ Submodule.zero_mem _)
  have hsup_eq : Submodule.span (ZMod 2) ({v, w} : Set (Fin n → ZMod 2)) =
      Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2)) ⊔
        Submodule.span (ZMod 2) ({w} : Set (Fin n → ZMod 2)) := by
    rw [show ({v, w} : Set (Fin n → ZMod 2)) = {v} ∪ {w} by ext; simp; tauto,
      Submodule.span_union]
  have hinf : Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2)) ⊓
      Submodule.span (ZMod 2) ({w} : Set (Fin n → ZMod 2)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases mem_span_singleton_zmod2.mp hx.1 with rfl | rfl
    · exact Submodule.zero_mem _
    · rcases mem_span_singleton_zmod2.mp hx.2 with hv0 | hvw
      · exact absurd hv0 hv
      · exact absurd (hvw.symm ▸ Submodule.subset_span rfl) hw
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2)))
    (Submodule.span (ZMod 2) ({w} : Set (Fin n → ZMod 2)))
  rw [← hsup_eq, hinf, finrank_bot, add_zero, finrank_span_singleton hv,
    finrank_span_singleton hw0] at hdim
  exact hdim.trans (by norm_num)

private theorem join_parallel_cosets_isKFlat {n : ℕ} {v : Fin n → ZMod 2} (hv : v ≠ 0)
    (S : Finset (Fin n → ZMod 2)) {A B : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (hAne : A ≠ ⊥) (hAdir : A.direction = Submodule.span (ZMod 2) {v})
    (hBne : B ≠ ⊥) (hBdir : B.direction = Submodule.span (ZMod 2) {v})
    (hAB : A ≠ B) :
    IsKFlat (ZMod 2) 2 (A ⊔ B) ∧
      (flatInter S (A ⊔ B)).card = (flatInter S A).card + (flatInter S B).card := by
  let Lv := Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2))
  obtain ⟨a, ha⟩ := (AffineSubspace.nonempty_iff_ne_bot A).mpr hAne
  obtain ⟨b, hb⟩ := (AffineSubspace.nonempty_iff_ne_bot B).mpr hBne
  have hAeq : A = cosetFlat Lv a := by dsimp [Lv]; rw [← hAdir, cosetFlat_direction_eq ha]
  have hBeq : B = cosetFlat Lv b := by dsimp [Lv]; rw [← hBdir, cosetFlat_direction_eq hb]
  have hw : b - a ∉ Lv := fun hmem ↦ hAB (by
    rw [hAeq, hBeq, cosetFlat_eq_iff, char2_sub_eq_add]
    rw [char2_sub_eq_add] at hmem
    simpa [add_comm] using hmem)
  let W := Submodule.span (ZMod 2) ({v, b - a} : Set (Fin n → ZMod 2))
  have hsup_eq : A ⊔ B = cosetFlat W a := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rw [hAeq]; intro x hx
      rw [mem_cosetFlat_iff] at hx ⊢
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hx
    · rw [hBeq]; intro x hx
      rw [mem_cosetFlat_iff] at hx ⊢
      have hxb : x - b ∈ W :=
        Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hx
      have hba : b - a ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      have hsum : (x - b) + (b - a) = x - a := by abel
      exact hsum ▸ W.add_mem hxb hba
    · intro x hx
      rw [mem_cosetFlat_iff] at hx
      have hv_dir : v ∈ (A ⊔ B).direction := by
        have hL : Lv ≤ (A ⊔ B).direction := by
          dsimp [Lv]; rw [← hAdir]
          exact AffineSubspace.direction_le (le_sup_left : A ≤ A ⊔ B)
        exact hL (Submodule.subset_span rfl)
      have hba_dir : b - a ∈ (A ⊔ B).direction :=
        AffineSubspace.vsub_mem_direction ((le_sup_right : B ≤ A ⊔ B) hb)
          ((le_sup_left : A ≤ A ⊔ B) ha)
      have hW_le : W ≤ (A ⊔ B).direction := Submodule.span_le.mpr (by
        intro u hu
        rcases hu with rfl | rfl
        · exact hv_dir
        · exact hba_dir)
      simpa [sub_add_cancel] using
        AffineSubspace.vadd_mem_of_mem_direction (hW_le hx) ((le_sup_left : A ≤ A ⊔ B) ha)
  have hdimW : Module.finrank (ZMod 2) W = 2 := finrank_span_pair_of_notMem hv hw
  have hkflat : IsKFlat (ZMod 2) 2 (A ⊔ B) := by
    rw [hsup_eq]; exact isKFlat_cosetFlat_iff.mpr hdimW
  have hmem_sup : ∀ x : Fin n → ZMod 2, x ∈ A ⊔ B ↔ x ∈ A ∨ x ∈ B := by
    intro x
    rw [hsup_eq, mem_cosetFlat_iff, hAeq, hBeq, mem_cosetFlat_iff, mem_cosetFlat_iff]
    constructor
    · intro hx
      obtain ⟨c₁, c₂, hlin⟩ := Submodule.mem_span_pair.mp hx
      rcases zmod2_cases c₂ with rfl | rfl
      · left; rw [zero_smul, add_zero] at hlin
        rw [← hlin]; exact Submodule.smul_mem Lv c₁ (Submodule.subset_span rfl)
      · right; rw [one_smul] at hlin
        have hxb : x - b = c₁ • v := by
          calc x - b = (x - a) - (b - a) := by abel
            _ = c₁ • v := by rw [← hlin]; abel
        rw [hxb]; exact Submodule.smul_mem Lv c₁ (Submodule.subset_span rfl)
    · rintro (hx | hx)
      · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hx
      · have hxb : x - b ∈ W :=
          Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hx
        have hba : b - a ∈ W := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
        exact (show (x - b) + (b - a) = x - a by abel) ▸ W.add_mem hxb hba
  have hinter_eq : flatInter S (A ⊔ B) = flatInter S A ∪ flatInter S B := by
    ext x; simp only [mem_flatInter, Finset.mem_union, hmem_sup]; tauto
  have hdisj : Disjoint (flatInter S A) (flatInter S B) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [mem_flatInter] at hxA hxB
    have h1 := cosetFlat_direction_eq hxA.2
    have h2 := cosetFlat_direction_eq hxB.2
    rw [hAdir] at h1; rw [hBdir] at h2
    exact hAB (h1.symm.trans h2)
  rw [hinter_eq, Finset.card_union_of_disjoint hdisj]
  exact ⟨hkflat, rfl⟩

/-- **Lemma `23flats_energy`**: For any $S \subseteq \mathbb{F}_2^n$, the number $F_{2, 3}(S)$ of
$[2, 3]$-flats induced by $S$ satisfies $6 \cdot F_{2, 3}(S) + E(S) = |S|^3$. -/
theorem six_mul_flatCount_two_three_add_addEnergy {n : ℕ} (S : Finset (Fin n → ZMod 2)) :
    6 * flatCount 2 3 S + Finset.addEnergy S S = S.card ^ 3 := by
  classical
  let U : Finset (Fin n → ZMod 2) := Finset.univ.erase 0
  let L (v : Fin n → ZMod 2) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    Submodule.span (ZMod 2) ({v} : Set (Fin n → ZMod 2))
  let P (t : ℕ) (v : Fin n → ZMod 2) : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    Finset.univ.filter fun A ↦ A ≠ ⊥ ∧ A.direction = L v ∧ (flatInter S A).card = t
  let T := U.sigma fun v ↦ P 2 v ×ˢ P 1 v
  let F23 : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    Finset.univ.filter fun H ↦ IsKFlat (ZMod 2) 2 H ∧ (flatInter S H).card = 3
  have hT_card : T.card = ∑ v ∈ U, parallelFlatCount (L v) 2 S * parallelFlatCount (L v) 1 S := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_product, parallelFlatCount_def, parallelFlatCount_def]
  have hmaps : ∀ t ∈ T, t.2.1 ⊔ t.2.2 ∈ F23 := by
    intro ⟨v, A, B⟩ ht
    rw [Finset.mem_sigma, Finset.mem_product] at ht
    rcases ht with ⟨hv, hA, hB⟩
    rw [Finset.mem_filter] at hA hB
    have hAB : A ≠ B := fun h ↦ by rw [h, hB.2.2.2] at hA; omega
    obtain ⟨hkflat, hcard⟩ :=
      join_parallel_cosets_isKFlat (Finset.ne_of_mem_erase hv) S hA.2.1 hA.2.2.1 hB.2.1
        hB.2.2.1 hAB
    rw [hA.2.2.2, hB.2.2.2] at hcard
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkflat, hcard⟩
  have hfiber : ∀ H ∈ F23, (T.filter fun t ↦ t.2.1 ⊔ t.2.2 = H).card = 3 := by
    intro H hH
    rw [Finset.mem_filter] at hH
    obtain ⟨_, hkH, hcardH⟩ := hH
    let Vdir : Finset (Fin n → ZMod 2) := Finset.univ.filter fun v ↦ v ≠ 0 ∧ v ∈ H.direction
    have hVdir_card : Vdir.card = 3 := by
      have hcard_dir : Fintype.card H.direction = 4 := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), hkH.finrank_direction, ZMod.card]
        norm_num
      have hbij : Vdir.card = (Finset.univ.erase (0 : H.direction)).card := by
        refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2.2⟩)
          (fun v hv ↦ Finset.mem_erase.mpr
            ⟨fun h0 ↦ (Finset.mem_filter.mp hv).2.1 (congrArg Subtype.val h0), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun w hw ↦ ?_)
        refine ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ ?_, w.2⟩, rfl⟩
        exact Finset.ne_of_mem_erase hw (Subtype.ext h0)
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_dir]
    rw [← hVdir_card]
    refine Finset.card_bij (fun t _ ↦ t.1) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
      (fun v hv ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product] at ht
      rcases ht with ⟨⟨hvU, hA, _⟩, rfl⟩
      rw [Finset.mem_filter] at hA
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ne_of_mem_erase hvU, ?_⟩
      have hL_le : L t.1 ≤ (t.2.1 ⊔ t.2.2).direction := by
        rw [← hA.2.2.1]
        exact AffineSubspace.direction_le le_sup_left
      exact hL_le (Submodule.subset_span rfl)
    · rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_product] at ht₁ ht₂
      rcases t₁ with ⟨v₁, A₁, B₁⟩
      rcases t₂ with ⟨v₂, A₂, B₂⟩
      dsimp only at heq
      subst heq
      rcases ht₁ with ⟨⟨hvU, hA₁, hB₁⟩, hsup₁⟩
      rcases ht₂ with ⟨⟨_, hA₂, hB₂⟩, hsup₂⟩
      rw [Finset.mem_filter] at hA₁ hB₁ hA₂ hB₂
      have hv0 : v₁ ≠ 0 := Finset.ne_of_mem_erase hvU
      have hA_eq : A₁ = A₂ := by
        by_contra hne
        obtain ⟨_, hcard_sup⟩ :=
          join_parallel_cosets_isKFlat hv0 S hA₁.2.1 hA₁.2.2.1 hA₂.2.1 hA₂.2.2.1 hne
        have hle_H : A₁ ⊔ A₂ ≤ H := sup_le (hsup₁ ▸ le_sup_left) (hsup₂ ▸ le_sup_left)
        have hsub : flatInter S (A₁ ⊔ A₂) ⊆ flatInter S H :=
          fun z hz ↦ mem_flatInter.mpr ⟨(mem_flatInter.mp hz).1, hle_H (mem_flatInter.mp hz).2⟩
        have hcard_le := Finset.card_le_card hsub
        rw [hcard_sup, hA₁.2.2.2, hA₂.2.2.2, hcardH] at hcard_le
        omega
      subst hA_eq
      have hB_eq : B₁ = B₂ := by
        by_contra hne
        have hcoset_univ_card : ∀ C : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
            C ≠ ⊥ → C.direction = L v₁ → (flatInter Finset.univ C).card = 2 := by
          intro C hCne hCdir
          have hKf : IsKFlat (ZMod 2) 1 C :=
            isKFlat_iff.mpr ⟨hCne, by rw [hCdir]; exact finrank_span_singleton hv0⟩
          simpa [ZMod.card] using card_flatInter_univ_of_isKFlat hKf
        have hdisj : ∀ {X Y : AffineSubspace (ZMod 2) (Fin n → ZMod 2)},
            X.direction = L v₁ → Y.direction = L v₁ → X ≠ Y →
            Disjoint (flatInter Finset.univ X) (flatInter Finset.univ Y) := by
          intro X Y hXd hYd hXY
          rw [Finset.disjoint_left]
          intro z hzX hzY
          have e1 := cosetFlat_direction_eq (mem_flatInter.mp hzX).2
          have e2 := cosetFlat_direction_eq (mem_flatInter.mp hzY).2
          rw [hXd] at e1; rw [hYd] at e2
          exact hXY (e1.symm.trans e2)
        have hAB1 : A₁ ≠ B₁ := fun h ↦ by rw [h, hB₁.2.2.2] at hA₁; omega
        have hAB2 : A₁ ≠ B₂ := fun h ↦ by rw [h, hB₂.2.2.2] at hA₁; omega
        have hsub_u : flatInter Finset.univ A₁ ∪ flatInter Finset.univ B₁ ∪
            flatInter Finset.univ B₂ ⊆ flatInter Finset.univ H := by
          intro z hz
          refine mem_flatInter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · rcases Finset.mem_union.mp hz1 with hza | hzb1
            · exact (hsup₁ ▸ le_sup_left) (mem_flatInter.mp hza).2
            · exact (hsup₁ ▸ le_sup_right) (mem_flatInter.mp hzb1).2
          · exact (hsup₂ ▸ le_sup_right) (mem_flatInter.mp hz2).2
        have hd1 : Disjoint (flatInter Finset.univ A₁) (flatInter Finset.univ B₁) :=
          hdisj hA₁.2.2.1 hB₁.2.2.1 hAB1
        have hd2 : Disjoint (flatInter Finset.univ A₁ ∪ flatInter Finset.univ B₁)
            (flatInter Finset.univ B₂) :=
          Finset.disjoint_union_left.mpr
            ⟨hdisj hA₁.2.2.1 hB₂.2.2.1 hAB2, hdisj hB₁.2.2.1 hB₂.2.2.1 hne⟩
        have hcard_le := Finset.card_le_card hsub_u
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
          hcoset_univ_card A₁ hA₁.2.1 hA₁.2.2.1, hcoset_univ_card B₁ hB₁.2.1 hB₁.2.2.1,
          hcoset_univ_card B₂ hB₂.2.1 hB₂.2.2.1] at hcard_le
        have hH_card : (flatInter Finset.univ H).card = 4 := by
          simpa [ZMod.card] using card_flatInter_univ_of_isKFlat hkH
        omega
      rw [hB_eq]
    · rw [Finset.mem_filter] at hv
      rcases hv with ⟨_, hv0, hvH⟩
      obtain ⟨x, hx⟩ := hkH.nonempty
      let C₁ : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := cosetFlat (L v) x
      have hC₁_le : C₁ ≤ H := by
        intro y hy
        rw [mem_cosetFlat_iff] at hy
        have hsub : y - x ∈ H.direction :=
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvH)) hy
        simpa [sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction hsub hx
      have hC₁_card : (flatInter Finset.univ C₁).card = 2 := by
        simpa [ZMod.card] using
          card_flatInter_univ_of_isKFlat (isKFlat_cosetFlat_iff.mpr (finrank_span_singleton hv0))
      have hH_card : (flatInter Finset.univ H).card = 4 := by
        simpa [ZMod.card] using card_flatInter_univ_of_isKFlat hkH
      have hdiff_ne : (flatInter Finset.univ H \ flatInter Finset.univ C₁).Nonempty := by
        rw [← Finset.card_pos]
        have hsub : flatInter Finset.univ C₁ ⊆ flatInter Finset.univ H :=
          fun z hz ↦ mem_flatInter.mpr ⟨Finset.mem_univ _, hC₁_le (mem_flatInter.mp hz).2⟩
        rw [Finset.card_sdiff_of_subset hsub, hH_card, hC₁_card]
        omega
      obtain ⟨w, hw_mem⟩ := hdiff_ne
      rw [Finset.mem_sdiff, mem_flatInter, mem_flatInter] at hw_mem
      have hwH : w ∈ H := hw_mem.1.2
      have hwC₁ : w ∉ C₁ := fun h ↦ hw_mem.2 ⟨Finset.mem_univ _, h⟩
      let C₂ : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := cosetFlat (L v) w
      have hC₂_le : C₂ ≤ H := by
        intro y hy
        rw [mem_cosetFlat_iff] at hy
        have hsub : y - w ∈ H.direction :=
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvH)) hy
        simpa [sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction hsub hwH
      have hC₁₂_ne : C₁ ≠ C₂ := fun h ↦ hwC₁ (h ▸ self_mem_cosetFlat (L v) w)
      have hC₂_flat : IsKFlat (ZMod 2) 1 C₂ :=
        isKFlat_cosetFlat_iff.mpr (finrank_span_singleton hv0)
      obtain ⟨hk_sup, hcard_sup_S⟩ := join_parallel_cosets_isKFlat hv0 S
        (cosetFlat_ne_bot (L v) x) (cosetFlat_direction (L v) x)
        (cosetFlat_ne_bot (L v) w) (cosetFlat_direction (L v) w) hC₁₂_ne
      have hsup_eq_H : C₁ ⊔ C₂ = H := by
        have hle : C₁ ⊔ C₂ ≤ H := sup_le hC₁_le hC₂_le
        have hsub_u : flatInter Finset.univ (C₁ ⊔ C₂) ⊆ flatInter Finset.univ H :=
          fun z hz ↦ mem_flatInter.mpr ⟨Finset.mem_univ _, hle (mem_flatInter.mp hz).2⟩
        have hcard_u : (flatInter Finset.univ (C₁ ⊔ C₂)).card = 4 := by
          simpa [ZMod.card] using card_flatInter_univ_of_isKFlat hk_sup
        have heq_u : flatInter Finset.univ (C₁ ⊔ C₂) = flatInter Finset.univ H :=
          Finset.eq_of_subset_of_card_le hsub_u (by rw [hcard_u, hH_card])
        ext z
        refine ⟨fun hz ↦ hle hz, fun hz ↦ ?_⟩
        have hmem := mem_flatInter.mpr ⟨Finset.mem_univ z, hz⟩
        exact (mem_flatInter.mp (heq_u.symm ▸ hmem)).2
      rw [hsup_eq_H, hcardH] at hcard_sup_S
      change 3 = (flatInter S C₁).card + (flatInter S C₂).card at hcard_sup_S
      have hle1 : (flatInter S C₁).card ≤ 2 := by
        simpa [ZMod.card] using card_flatInter_le_pow S
          (isKFlat_cosetFlat_iff.mpr (finrank_span_singleton hv0))
      have hle2 : (flatInter S C₂).card ≤ 2 := by
        simpa [ZMod.card] using card_flatInter_le_pow S hC₂_flat
      rcases (by omega : ((flatInter S C₁).card = 2 ∧ (flatInter S C₂).card = 1) ∨
          ((flatInter S C₁).card = 1 ∧ (flatInter S C₂).card = 2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨⟨v, C₁, C₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, cosetFlat_ne_bot _ _, cosetFlat_direction _ _,
            h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, cosetFlat_ne_bot _ _,
            cosetFlat_direction _ _, h2⟩⟩⟩, hsup_eq_H⟩, rfl⟩
        exact Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩
      · refine ⟨⟨v, C₂, C₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, cosetFlat_ne_bot _ _, cosetFlat_direction _ _,
            h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, cosetFlat_ne_bot _ _,
            cosetFlat_direction _ _, h1⟩⟩⟩, (sup_comm C₂ C₁).trans hsup_eq_H⟩, rfl⟩
        exact Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩
  have h3F23 : 3 * flatCount 2 3 S = T.card := by
    rw [flatCount_def]
    change 3 * F23.card = T.card
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hT_eval : 2 * T.card =
      2 * (S.card * S.card.choose 2) - 4 * ∑ v ∈ U, diffPairCount S v ^ 2 := by
    rw [hT_card]
    have hcongr : ∑ v ∈ U, parallelFlatCount (L v) 2 S * parallelFlatCount (L v) 1 S =
        ∑ v ∈ U, diffPairCount S v * (S.card - 2 * diffPairCount S v) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
      rw [parallelFlatCount_span_two_eq S hv0, parallelFlatCount_span_one_eq S hv0]
    rw [hcongr, Finset.mul_sum]
    have hsum_step : ∑ v ∈ U, 2 * (diffPairCount S v * (S.card - 2 * diffPairCount S v)) =
        ∑ v ∈ U, (2 * S.card * diffPairCount S v - 4 * diffPairCount S v ^ 2) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have h2 := two_mul_diffPairCount_le_card S v
      have hle4 : 4 * diffPairCount S v ^ 2 ≤ 2 * S.card * diffPairCount S v := by nlinarith
      zify [h2, hle4]
      ring
    rw [hsum_step]
    have hle_sum : ∀ v ∈ U, 4 * diffPairCount S v ^ 2 ≤ 2 * S.card * diffPairCount S v := by
      intro v _
      have h2 := two_mul_diffPairCount_le_card S v
      nlinarith
    have hsum_sub :
        ∑ v ∈ U, (2 * S.card * diffPairCount S v - 4 * diffPairCount S v ^ 2) +
          ∑ v ∈ U, 4 * diffPairCount S v ^ 2 =
          ∑ v ∈ U, 2 * S.card * diffPairCount S v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact Nat.sub_add_cancel (hle_sum v ‹_›)
    have hsum_eq : ∑ v ∈ U, 2 * S.card * diffPairCount S v = 2 * (S.card * S.card.choose 2) := by
      rw [← Finset.mul_sum]
      change 2 * S.card * ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), diffPairCount S v = _
      rw [sum_diffPairCount_eq_choose]
      ring
    rw [← Finset.mul_sum] at hsum_sub
    have hsum_sub_eq : ∑ v ∈ U, (2 * S.card * diffPairCount S v - 4 * diffPairCount S v ^ 2) =
        2 * (S.card * S.card.choose 2) - 4 * ∑ v ∈ U, diffPairCount S v ^ 2 := by
      rw [hsum_eq] at hsum_sub
      omega
    exact hsum_sub_eq
  have h2choose : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
    rw [Nat.choose_two_right]
    rcases Nat.even_or_odd' S.card with ⟨k, hk | hk⟩ <;> rw [hk]
    · have : 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) := by ring
      omega
    · have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by simp; ring
      omega
  have hE := addEnergy_eq_card_sq_add_four_sum S
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hF0 : flatCount 2 3 S = 0 := by
      rw [Finset.card_eq_zero.mp h0, flatCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro H _ ⟨_, hcard⟩
      have hle := Finset.card_le_card (flatInter_subset (∅ : Finset _) H)
      rw [Finset.card_empty] at hle
      omega
    have hE0 : Finset.addEnergy S S = 0 := by rw [Finset.card_eq_zero.mp h0]; simp
    rw [h0, hF0, hE0]; norm_num
  · have hcube : S.card ^ 2 * (S.card - 1) + S.card ^ 2 = S.card ^ 3 := by
      calc S.card ^ 2 * (S.card - 1) + S.card ^ 2
          = S.card ^ 2 * ((S.card - 1) + 1) := by ring
        _ = S.card ^ 2 * S.card := by rw [Nat.sub_add_cancel hpos]
        _ = S.card ^ 3 := by ring
    have hmul_eq : 2 * (S.card * S.card.choose 2) = S.card ^ 2 * (S.card - 1) := by
      calc 2 * (S.card * S.card.choose 2) = S.card * (2 * S.card.choose 2) := by ring
        _ = S.card * (S.card * (S.card - 1)) := by rw [h2choose]
        _ = S.card ^ 2 * (S.card - 1) := by ring
    have hE_le := addEnergy_le_card_pow_three S
    have hsum_U : 4 * ∑ v ∈ U, diffPairCount S v ^ 2 = Finset.addEnergy S S - S.card ^ 2 := by
      change 4 * ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), diffPairCount S v ^ 2 = _
      omega
    omega

/-- Real-valued form of Lemma `23flats_energy`: $F_{2, 3}(S) = \frac{1}{6}(|S|^3 - E(S))$. -/
theorem flatCount_two_three_eq {n : ℕ} (S : Finset (Fin n → ZMod 2)) :
    (flatCount 2 3 S : ℝ) = ((S.card : ℝ) ^ 3 - (Finset.addEnergy S S : ℝ)) / 6 := by
  have h := six_mul_flatCount_two_three_add_addEnergy S
  have hR : (6 : ℝ) * (flatCount 2 3 S : ℝ) + (Finset.addEnergy S S : ℝ) = (S.card : ℝ) ^ 3 := by
    exact_mod_cast h
  linarith

/-- Equality in $E(S) \le |S|^3$ holds for nonempty $S \subseteq \mathbb{F}_2^n$ if and only if
$S$ is a $d$-flat for some $d \le n$ (`main.tex`, line 653). -/
theorem addEnergy_eq_card_pow_three_iff {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hS : S.Nonempty) :
    Finset.addEnergy S S = S.card ^ 3 ↔
      ∃ (d : ℕ) (A : AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
        d ≤ n ∧ IsKFlat (ZMod 2) d A ∧ S = flatInter Finset.univ A := by
  classical
  have h23 := six_mul_flatCount_two_three_add_addEnergy S
  have hzero : Finset.addEnergy S S = S.card ^ 3 ↔ flatCount 2 3 S = 0 := by omega
  rw [hzero, flatCount_def 2 3 S, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have hiff : (∀ x ∈ Finset.univ, ¬ (IsKFlat (ZMod 2) 2 x ∧ (flatInter S x).card = 3)) ↔
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + y + z ∈ S := by
    constructor
    · intro hno x hx y hy z hz
      by_contra hnot
      obtain ⟨H, hH, hcard⟩ := (exists_two_three_flat_iff S).mpr ⟨x, hx, y, hy, z, hz, hnot⟩
      exact hno H (Finset.mem_univ H) ⟨hH, hcard⟩
    · rintro hclosed H _ ⟨hH, hcard⟩
      obtain ⟨x, hx, y, hy, z, hz, hnot⟩ := (exists_two_three_flat_iff S).mp ⟨H, hH, hcard⟩
      exact hnot (hclosed x hx y hy z hz)
  exact hiff.trans (forall_add_three_mem_iff_exists_kFlat hS)

/-- If a nonempty subset $S \subseteq \mathbb{F}_2^n$ attains the maximal additive energy
$E(S) = |S|^3$, then $|S| = 2^d$ for some $d \le n$ (`main.tex`, line 653). -/
theorem exists_card_eq_two_pow_of_addEnergy_eq {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hS : S.Nonempty) (hE : Finset.addEnergy S S = S.card ^ 3) :
    ∃ d : ℕ, d ≤ n ∧ S.card = 2 ^ d := by
  obtain ⟨d, A, hd, hA, rfl⟩ := (addEnergy_eq_card_pow_three_iff hS).mp hE
  exact ⟨d, hd, by simpa [ZMod.card] using card_flatInter_univ_of_isKFlat hA⟩

/-! ### Rich-Difference Bound via Disjoint-Union Hypercube Cuts -/

private theorem exists_fin_linearIndependent_mem {n m : ℕ} (S : Finset (Fin n → ZMod 2))
    (hdim : m ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set (Fin n → ZMod 2)))) :
    ∃ v : Fin m → (Fin n → ZMod 2), (∀ j, v j ∈ S) ∧ LinearIndependent (ZMod 2) v := by
  induction m with
  | zero =>
      exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, linearIndependent_empty_type⟩
  | succ m ih =>
      obtain ⟨v, hvS, hv_ind⟩ := ih (Nat.le_of_succ_le hdim)
      let W : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
      have hW_dim : Module.finrank (ZMod 2) W ≤ m := by
        rw [show W = Submodule.span (ZMod 2) (Set.range v) from rfl,
          finrank_span_eq_card hv_ind, Fintype.card_fin]
      have hnot_sub : ¬ (S : Set (Fin n → ZMod 2)) ⊆ (W : Set (Fin n → ZMod 2)) := by
        intro hsub
        have hle : Submodule.span (ZMod 2) (S : Set (Fin n → ZMod 2)) ≤ W :=
          Submodule.span_le.mpr hsub
        have hfin : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (S : Set (Fin n → ZMod 2))) ≤
            Module.finrank (ZMod 2) W := Submodule.finrank_mono hle
        omega
      rw [Set.not_subset] at hnot_sub
      obtain ⟨w, hwS, hwW⟩ := hnot_sub
      refine ⟨Fin.snoc v w, fun j ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa using hwS
        · simpa using hvS i
      · rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_castSucc] at hc
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
        have hlast0 : c (Fin.last m) = 0 := by
          by_contra hnz
          rcases zmod2_cases (c (Fin.last m)) with hc0 | hc1
          · exact hnz hc0
          · rw [hc1, one_smul] at hc
            have hw_eq : w = ∑ i : Fin m, c i.castSucc • v i := by
              calc w = w + (∑ i : Fin m, c i.castSucc • v i + ∑ i : Fin m, c i.castSucc • v i) := by
                    rw [char2_add_self, add_zero]
                _ = (∑ i : Fin m, c i.castSucc • v i + w) + ∑ i : Fin m, c i.castSucc • v i := by
                    abel
                _ = ∑ i : Fin m, c i.castSucc • v i := by rw [hc, zero_add]
            have hw_mem : w ∈ W := hw_eq ▸ Submodule.sum_mem W fun i _ ↦
              Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
            exact hwW hw_mem
        rw [hlast0, zero_smul, add_zero] at hc
        have hinit := Fintype.linearIndependent_iff.mp hv_ind (fun i ↦ c i.castSucc) hc
        intro j
        exact Fin.lastCases hlast0 (fun i ↦ hinit i) j

/-- **Proposition `manyrichdiff`**: Given $m, b, c, d, n \ge 1$ with $d < b$ and
$r_{2^{b + 1}}(m) \ge 2^d$, if $S \subseteq \mathbb{F}_2^n$ of size $m$ has at least $2^b$ distinct
nonzero differences $v$ with $p_v \ge c$, then $(b + 1)(m - 2c) \ge 2^d(b + 1 - d)$. -/
theorem manyrichdiff {m b c d n : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hdb : d < b)
    (hres : 2 ^ d ≤ leastAbsResidue (2 ^ (b + 1)) m)
    {S : Finset (Fin n → ZMod 2)} (hScard : S.card = m)
    (hrich : 2 ^ b ≤ ((Finset.univ.erase (0 : Fin n → ZMod 2)).filter
      (fun v ↦ c ≤ diffPairCount S v)).card) :
    2 ^ d * (b + 1 - d) ≤ (b + 1) * (m - 2 * c) := by
  classical
  let Vrich : Finset (Fin n → ZMod 2) :=
    (Finset.univ.erase 0).filter (fun v ↦ c ≤ diffPairCount S v)
  have hVrich_card : 2 ^ b ≤ Vrich.card := hrich
  let L0 : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Vrich : Set _)
  have hdim0 : b + 1 ≤ Module.finrank (ZMod 2) L0 := by
    by_contra hlt
    have hle : Module.finrank (ZMod 2) L0 ≤ b := by omega
    have hcard_L0 : Fintype.card L0 ≤ 2 ^ b := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
      exact Nat.pow_le_pow_right (by omega) hle
    have hsub : Vrich ⊆
        ((Finset.univ : Finset L0).map ⟨Subtype.val, Subtype.val_injective⟩).erase 0 := by
      intro v hv
      have hv0 : v ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hv).1
      have hvL : v ∈ L0 := Submodule.subset_span hv
      exact Finset.mem_erase.mpr ⟨hv0, Finset.mem_map.mpr ⟨⟨v, hvL⟩, Finset.mem_univ _, rfl⟩⟩
    have hle_card := Finset.card_le_card hsub
    have h0mem : (0 : Fin n → ZMod 2) ∈
        (Finset.univ : Finset L0).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩
    rw [Finset.card_erase_of_mem h0mem, Finset.card_map, Finset.card_univ] at hle_card
    have h1 : 1 ≤ Fintype.card L0 := Fintype.card_pos
    omega
  obtain ⟨v, hv_rich, hv_ind⟩ := exists_fin_linearIndependent_mem Vrich hdim0
  have hv_ne : ∀ j, v j ≠ 0 := fun j ↦ Finset.ne_of_mem_erase (Finset.mem_filter.mp (hv_rich j)).1
  let L : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range v)
  have hLdim : Module.finrank (ZMod 2) L = b + 1 := by
    rw [finrank_span_eq_card hv_ind, Fintype.card_fin]
  let cosets : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    Finset.univ.filter fun C ↦ C ≠ ⊥ ∧ C.direction = L
  let partialC : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    cosets.filter fun C ↦ 1 ≤ (flatInter S C).card ∧ (flatInter S C).card < 2 ^ (b + 1)
  let fullC : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
    cosets.filter fun C ↦ (flatInter S C).card = 2 ^ (b + 1)
  have hcoset_le : ∀ C ∈ cosets, (flatInter S C).card ≤ 2 ^ (b + 1) := by
    intro C hC
    rw [Finset.mem_filter] at hC
    have hK : IsKFlat (ZMod 2) (b + 1) C := isKFlat_iff.mpr ⟨hC.2.1, by rw [hC.2.2, hLdim]⟩
    simpa [ZMod.card] using card_flatInter_le_pow S hK
  have hm_decomp : m = fullC.card * 2 ^ (b + 1) + ∑ C ∈ partialC, (flatInter S C).card := by
    have hdisj : (cosets : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2))).PairwiseDisjoint
        (fun C ↦ flatInter S C) := by
      intro C₁ h₁ C₂ h₂ hne
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have e₁ := cosetFlat_direction_eq (mem_flatInter.mp hx₁).2
      have e₂ := cosetFlat_direction_eq (mem_flatInter.mp hx₂).2
      rw [h₁.2.2] at e₁; rw [h₂.2.2] at e₂
      exact hne (e₁.symm.trans e₂)
    have hpart : S = cosets.biUnion (fun C ↦ flatInter S C) := by
      ext x
      simp only [cosets, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_flatInter]
      exact ⟨fun hx ↦ ⟨cosetFlat L x, ⟨cosetFlat_ne_bot L x, cosetFlat_direction L x⟩,
          hx, self_mem_cosetFlat L x⟩,
        fun ⟨_, _, hx, _⟩ ↦ hx⟩
    have hm_sum : m = ∑ C ∈ cosets, (flatInter S C).card := by
      rw [← hScard]
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion hdisj
    rw [hm_sum]
    have hsplit : ∑ C ∈ cosets, (flatInter S C).card =
        ∑ C ∈ fullC, (flatInter S C).card + ∑ C ∈ partialC, (flatInter S C).card := by
      have hsub_full : fullC ⊆ cosets := Finset.filter_subset _ _
      have hsub_part : partialC ⊆ cosets := Finset.filter_subset _ _
      have hdisj_fp : Disjoint fullC partialC := by
        rw [Finset.disjoint_left]
        intro C h₁ h₂
        rw [Finset.mem_filter] at h₁ h₂
        omega
      have hzero : ∀ C ∈ cosets \ (fullC ∪ partialC), (flatInter S C).card = 0 := by
        intro C hC
        rw [Finset.mem_sdiff, Finset.mem_union] at hC
        have hle := hcoset_le C hC.1
        by_contra hnz
        by_cases hfull : (flatInter S C).card = 2 ^ (b + 1)
        · exact hC.2 (Or.inl (Finset.mem_filter.mpr ⟨hC.1, hfull⟩))
        · exact hC.2 (Or.inr (Finset.mem_filter.mpr ⟨hC.1, by omega, by omega⟩))
      rw [← Finset.sum_sdiff (Finset.union_subset hsub_full hsub_part),
        Finset.sum_congr rfl hzero, Finset.sum_const_zero, zero_add,
        Finset.sum_union hdisj_fp]
    rw [hsplit]
    congr 1
    have hconst : ∑ C ∈ fullC, (flatInter S C).card = ∑ _C ∈ fullC, 2 ^ (b + 1) :=
      Finset.sum_congr rfl fun C hC ↦ (Finset.mem_filter.mp hC).2
    rw [hconst, Finset.sum_const, smul_eq_mul]
  have hpartial_ne : partialC.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty, add_zero] at hm_decomp
    have hres_zero := leastAbsResidue_le_natAbs_sub_mul (2 ^ (b + 1)) m (fullC.card : ℤ)
    have hzero : ((m : ℤ) - (fullC.card : ℤ) * ((2 ^ (b + 1) : ℕ) : ℤ)).natAbs = 0 := by
      rw [hm_decomp]; push_cast; simp
    rw [hzero] at hres_zero
    have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  let ℓ := partialC.card
  have hℓ_pos : 1 ≤ ℓ := Finset.card_pos.mpr hpartial_ne
  let cEquiv : Fin ℓ ≃ partialC := (Fintype.equivFinOfCardEq (by simp [ℓ])).symm
  let cosetAt (i : Fin ℓ) : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := (cEquiv i).1
  have hcosetAt_mem (i : Fin ℓ) : cosetAt i ∈ partialC := (cEquiv i).2
  have hcosetAt_inj : Function.Injective cosetAt :=
    fun i j h ↦ cEquiv.injective (Subtype.ext h)
  have hcosetAt_ne (i : Fin ℓ) : cosetAt i ≠ ⊥ :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hcosetAt_mem i)).1).2.1
  have hcosetAt_dir (i : Fin ℓ) : (cosetAt i).direction = L :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hcosetAt_mem i)).1).2.2
  let basePt (i : Fin ℓ) : Fin n → ZMod 2 :=
    Classical.choose ((AffineSubspace.nonempty_iff_ne_bot _).mpr (hcosetAt_ne i))
  have hbasePt_mem (i : Fin ℓ) : basePt i ∈ cosetAt i :=
    Classical.choose_spec ((AffineSubspace.nonempty_iff_ne_bot _).mpr (hcosetAt_ne i))
  let linSum (y : Fin (b + 1) → ZMod 2) : Fin n → ZMod 2 := ∑ j, y j • v j
  have hlinSum_mem (y : Fin (b + 1) → ZMod 2) : linSum y ∈ L :=
    Submodule.sum_mem L fun j _ ↦ Submodule.smul_mem L (y j) (Submodule.subset_span ⟨j, rfl⟩)
  have hlinSum_inj : Function.Injective linSum := by
    intro y₁ y₂ heq
    have h0 : ∑ j, (y₁ j - y₂ j) • v j = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    have hcoord := Fintype.linearIndependent_iff.mp hv_ind (y₁ - y₂) h0
    ext j; exact sub_eq_zero.mp (hcoord j)
  have hlinSum_surj : ∀ w ∈ L, ∃ y : Fin (b + 1) → ZMod 2, linSum y = w := by
    intro w hw
    let eL : (Fin (b + 1) → ZMod 2) ≃ₗ[ZMod 2] L :=
      LinearEquiv.ofBijective
        { toFun := fun y ↦ ⟨linSum y, hlinSum_mem y⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (by
            change linSum (y₁ + y₂) = linSum y₁ + linSum y₂
            simp only [linSum, Pi.add_apply, add_smul, Finset.sum_add_distrib])
          map_smul' := fun c y ↦ Subtype.ext (by
            change linSum (c • y) = c • linSum y
            simp only [linSum, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]) }
        ⟨fun y₁ y₂ h ↦ hlinSum_inj (congrArg Subtype.val h),
         (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
            rw [Module.finrank_fin_fun, hLdim])).mp
           (fun y₁ y₂ h ↦ hlinSum_inj (congrArg Subtype.val h))⟩
    obtain ⟨y, hy⟩ := eL.surjective ⟨w, hw⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  let φ (p : Fin ℓ × (Fin (b + 1) → ZMod 2)) : Fin n → ZMod 2 := basePt p.1 + linSum p.2
  have hφ_mem (i : Fin ℓ) (y : Fin (b + 1) → ZMod 2) : φ (i, y) ∈ cosetAt i := by
    have hcos : cosetAt i = cosetFlat L (basePt i) := by
      rw [← hcosetAt_dir i, cosetFlat_direction_eq (hbasePt_mem i)]
    rw [hcos, mem_cosetFlat_iff]
    simpa [φ] using hlinSum_mem y
  have hφ_inj : Function.Injective φ := by
    intro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ heq
    have hi : i₁ = i₂ := by
      by_contra hne
      have hdisj : cosetAt i₁ ≠ cosetAt i₂ := fun h ↦ hne (hcosetAt_inj h)
      have h1 := hφ_mem i₁ y₁
      have h2 := heq ▸ hφ_mem i₂ y₂
      have e₁ := cosetFlat_direction_eq h1
      have e₂ := cosetFlat_direction_eq h2
      rw [hcosetAt_dir i₁] at e₁; rw [hcosetAt_dir i₂] at e₂
      exact hdisj (e₁.symm.trans e₂)
    subst hi
    congr 1
    exact hlinSum_inj (add_left_cancel heq)
  let sliceS (i : Fin ℓ) : Finset (Fin (b + 1) → ZMod 2) :=
    Finset.univ.filter fun y ↦ φ (i, y) ∈ S
  have hsliceS_card (i : Fin ℓ) : (sliceS i).card = (flatInter S (cosetAt i)).card := by
    refine Finset.card_bij (fun y _ ↦ φ (i, y)) (fun y hy ↦ ?_)
      (fun y₁ _ y₂ _ h ↦ (Prod.mk.inj (hφ_inj h)).2) (fun x hx ↦ ?_)
    · rw [Finset.mem_filter] at hy
      exact mem_flatInter.mpr ⟨hy.2, hφ_mem i y⟩
    · rw [mem_flatInter] at hx
      have hcos : cosetAt i = cosetFlat L (basePt i) := by
        rw [← hcosetAt_dir i, cosetFlat_direction_eq (hbasePt_mem i)]
      rw [hcos, mem_cosetFlat_iff] at hx
      obtain ⟨y, hy⟩ := hlinSum_surj (x - basePt i) hx.2
      have hxy : φ (i, y) = x := by dsimp [φ]; rw [hy, add_sub_cancel]
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy ▸ hx.1⟩, hxy⟩
  let A : Finset (Fin ℓ × (Fin (b + 1) → ZMod 2)) :=
    Finset.univ.filter fun p ↦
      if (sliceS p.1).card ≤ 2 ^ b then p.2 ∈ sliceS p.1 else p.2 ∉ sliceS p.1
  let sliceA (i : Fin ℓ) : Finset (Fin (b + 1) → ZMod 2) :=
    (A.filter fun p ↦ p.1 = i).image Prod.snd
  have hsliceA_eq (i : Fin ℓ) :
      sliceA i = if (sliceS i).card ≤ 2 ^ b then sliceS i else (sliceS i)ᶜ := by
    ext y
    simp only [sliceA, A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : (sliceS i).card ≤ 2 ^ b
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
      constructor
      · rintro ⟨⟨j, z⟩, ⟨hz, hj⟩, rfl⟩
        dsimp only at hj
        subst hj
        rwa [ite_eq_left_iff.mpr fun h' ↦ absurd h h'] at hz
      · intro hy
        exact ⟨(i, y), ⟨by rwa [ite_eq_left_iff.mpr fun h' ↦ absurd h h'], rfl⟩, rfl⟩
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, Finset.mem_compl]
      constructor
      · rintro ⟨⟨j, z⟩, ⟨hz, hj⟩, rfl⟩
        dsimp only at hj
        subst hj
        rwa [ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hz
      · intro hy
        exact ⟨(i, y), ⟨by rwa [ite_eq_right_iff.mpr fun h' ↦ absurd h' h], rfl⟩, rfl⟩
  have hsliceA_each (i : Fin ℓ) :
      1 ≤ (A.filter fun p ↦ p.1 = i).card ∧
        (A.filter fun p ↦ p.1 = i).card ≤ 2 ^ (b + 1 - 1) := by
    have hcard_eq : (A.filter fun p ↦ p.1 = i).card = (sliceA i).card := by
      symm
      refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h ↦ ?_
      simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
    have hpart_i := (Finset.mem_filter.mp (hcosetAt_mem i)).2
    rw [← hsliceS_card i] at hpart_i
    rw [hcard_eq, hsliceA_eq i, show b + 1 - 1 = b by omega]
    split_ifs with h
    · omega
    · have hc_card : (sliceS i)ᶜ.card = 2 ^ (b + 1) - (sliceS i).card := by
        rw [Finset.card_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [hc_card]
      have h2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
      omega
  have hA_card : 2 ^ d ≤ A.card := by
    have hsum_A : A.card = ∑ i : Fin ℓ, (sliceA i).card := by
      have hcard_each : ∀ i : Fin ℓ, (sliceA i).card = (A.filter fun p ↦ p.1 = i).card := by
        intro i
        refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h ↦ ?_
        simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h
      simp_rw [hcard_each]
      exact Finset.card_eq_sum_card_fiberwise (fun p _ ↦ Finset.mem_univ p.1)
    let I1 : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ (sliceS i).card ≤ 2 ^ b
    let I2 : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ 2 ^ b < (sliceS i).card
    have hI_disj : Disjoint I1 I2 := by
      rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_filter] at h1 h2; omega
    have hI_union : I1 ∪ I2 = Finset.univ := by
      ext i; simp only [I1, I2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Nat.lt_or_ge _ _).symm
    have hpartial_sum : ∑ C ∈ partialC, (flatInter S C).card = ∑ i : Fin ℓ, (sliceS i).card := by
      have h1 : ∑ C ∈ partialC, (flatInter S C).card =
          ∑ i : Fin ℓ, (flatInter S (cosetAt i)).card := by
        symm
        refine Finset.sum_bij (fun i _ ↦ cosetAt i) (fun i _ ↦ hcosetAt_mem i)
          (fun _ _ _ _ h ↦ hcosetAt_inj h) (fun C hC ↦ ?_) (fun _ _ ↦ rfl)
        exact ⟨cEquiv.symm ⟨C, hC⟩, Finset.mem_univ _, by simp [cosetAt]⟩
      rw [h1]
      exact Finset.sum_congr rfl fun i _ ↦ (hsliceS_card i).symm
    have hI2_eq : ∀ i ∈ I2, ((sliceS i).card : ℤ) =
        (2 ^ (b + 1) : ℤ) - ((sliceA i).card : ℤ) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [hsliceA_eq i, ite_eq_right_iff.mpr (by omega), Finset.card_compl,
        Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hlt : (sliceS i).card < 2 ^ (b + 1) := by
        rw [hsliceS_card i]; exact (Finset.mem_filter.mp (hcosetAt_mem i)).2.2
      rw [Nat.cast_sub hlt.le, Nat.cast_pow, Nat.cast_ofNat]
      ring
    have hI1_eq : ∀ i ∈ I1, ((sliceS i).card : ℤ) = ((sliceA i).card : ℤ) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [hsliceA_eq i, ite_eq_left_iff.mpr fun h' ↦ absurd hi.2 h']
    have hm_int : (m : ℤ) - ((fullC.card + I2.card : ℕ) : ℤ) * ((2 ^ (b + 1) : ℕ) : ℤ) =
        ∑ i ∈ I1, ((sliceA i).card : ℤ) - ∑ i ∈ I2, ((sliceA i).card : ℤ) := by
      have hmZ : (m : ℤ) = (fullC.card : ℤ) * (2 ^ (b + 1) : ℤ) +
          ∑ i : Fin ℓ, ((sliceS i).card : ℤ) := by
        exact_mod_cast (hm_decomp.trans (by rw [hpartial_sum]))
      rw [hmZ, ← hI_union, Finset.sum_union hI_disj,
        Finset.sum_congr rfl hI1_eq, Finset.sum_congr rfl hI2_eq,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      push_cast; ring
    have hnatAbs_le :
        ((m : ℤ) - ((fullC.card + I2.card : ℕ) : ℤ) * ((2 ^ (b + 1) : ℕ) : ℤ)).natAbs ≤
          A.card := by
      have hle1 : |(m : ℤ) - ((fullC.card + I2.card : ℕ) : ℤ) * ((2 ^ (b + 1) : ℕ) : ℤ)| ≤
          (A.card : ℤ) := by
        rw [hm_int]
        calc |∑ i ∈ I1, ((sliceA i).card : ℤ) - ∑ i ∈ I2, ((sliceA i).card : ℤ)|
            ≤ |∑ i ∈ I1, ((sliceA i).card : ℤ)| + |∑ i ∈ I2, ((sliceA i).card : ℤ)| :=
              abs_sub _ _
          _ = ∑ i ∈ I1, ((sliceA i).card : ℤ) + ∑ i ∈ I2, ((sliceA i).card : ℤ) := by
              rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _),
                abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
          _ = ∑ i : Fin ℓ, ((sliceA i).card : ℤ) := by
              rw [← Finset.sum_union hI_disj, hI_union]
          _ = (A.card : ℤ) := by exact_mod_cast hsum_A.symm
      exact_mod_cast (Int.natCast_natAbs _).symm ▸ hle1
    have hres_le := leastAbsResidue_le_natAbs_sub_mul (2 ^ (b + 1)) m (fullC.card + I2.card : ℕ)
    exact hres.trans (hres_le.trans hnatAbs_le)
  have hcut := cutcrossing_edges_2 (n := b + 1) (k := ℓ) (d := d) (by omega) hℓ_pos
    (by omega : d + 2 ≤ b + 1) A hA_card hsliceA_each
  have hslice_compl (i : Fin ℓ) :
      ((Aᶜ.filter fun p ↦ p.1 = i).image Prod.snd) = (sliceA i)ᶜ := by
    ext y
    simp only [sliceA, Finset.mem_image, Finset.mem_filter, Finset.mem_compl]
    constructor
    · rintro ⟨⟨j, z⟩, ⟨hjA, rfl⟩, rfl⟩ ⟨⟨j', z'⟩, ⟨hj'A, rfl⟩, rfl⟩
      exact hjA hj'A
    · intro hnot
      exact ⟨(i, y), ⟨fun hmem ↦ hnot ⟨(i, y), ⟨hmem, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  have hcut_de : graphCutEdgeCount (multiHypercubeF2 ℓ (b + 1)) A Aᶜ =
      ∑ i : Fin ℓ, graphCutEdgeCount (hypercubeF2 (b + 1)) (sliceS i) (sliceS i)ᶜ := by
    rw [graphCutEdgeCount_multiHypercubeF2_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change graphCutEdgeCount (hypercubeF2 (b + 1)) (sliceA i)
      ((Aᶜ.filter fun p ↦ p.1 = i).image Prod.snd) = _
    rw [hslice_compl i, hsliceA_eq i]
    split_ifs
    · rfl
    · rw [compl_compl, graphCutEdgeCount_symm]
  have hcut_dir : graphCutEdgeCount (multiHypercubeF2 ℓ (b + 1)) A Aᶜ =
      ∑ j : Fin (b + 1), ∑ i : Fin ℓ,
        ((sliceS i).filter fun y ↦ y + Pi.single j 1 ∉ sliceS i).card := by
    rw [hcut_de]
    simp_rw [cutEdgeCount_hypercubeF2_eq_sum]
    exact Finset.sum_comm
  have hdir_le : ∀ j : Fin (b + 1),
      (∑ i : Fin ℓ, ((sliceS i).filter fun y ↦ y + Pi.single j 1 ∉ sliceS i).card) ≤
        m - 2 * c := by
    intro j
    let T_j := Finset.univ.sigma fun i : Fin ℓ ↦
      (sliceS i).filter fun y ↦ y + Pi.single j 1 ∉ sliceS i
    have hT_card : T_j.card =
        ∑ i : Fin ℓ, ((sliceS i).filter fun y ↦ y + Pi.single j 1 ∉ sliceS i).card := by
      dsimp [T_j]; rw [Finset.card_sigma]
    have hT_le : T_j.card ≤ (S.filter fun x ↦ x + v j ∉ S).card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ φ (p.1, p.2)) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ h ↦ ?_)
      · rw [Finset.mem_coe, Finset.mem_sigma] at hp
        rcases hp with ⟨_, hy⟩
        rw [Finset.mem_filter] at hy
        have h1 : φ (p.1, p.2) ∈ S := (Finset.mem_filter.mp hy.1).2
        have hstep : φ (p.1, p.2) + v j = φ (p.1, p.2 + Pi.single j 1) := by
          have hsingle :
              ∑ r : Fin (b + 1), (Pi.single j (1 : ZMod 2) : Fin (b + 1) → ZMod 2) r • v r =
                v j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro r _ hr; simp [hr]
            · intro hmem; exact absurd (Finset.mem_univ j) hmem
          calc φ (p.1, p.2) + v j
              = basePt p.1 + (∑ r : Fin (b + 1), p.2 r • v r + v j) := by
                  dsimp [φ, linSum]; abel
            _ = basePt p.1 +
                  ∑ r : Fin (b + 1),
                    (p.2 r + (Pi.single j (1 : ZMod 2) : Fin (b + 1) → ZMod 2) r) • v r := by
                  congr 1
                  rw [← hsingle, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun r _ ↦ (add_smul _ _ _).symm
        have h2 : φ (p.1, p.2) + v j ∉ S := by
          rw [hstep]
          intro hmem
          exact hy.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        exact Finset.mem_filter.mpr ⟨h1, h2⟩
      · have heq := hφ_inj h
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Sigma.ext h1 (heq_of_eq h2)
    have hcomp_card : (S.filter fun x ↦ x + v j ∉ S).card = m - 2 * diffPairCount S (v j) := by
      have hsum := Finset.card_filter_add_card_filter_not (s := S) (p := fun x ↦ x + v j ∈ S)
      rw [← two_mul_diffPairCount_eq S (hv_ne j), hScard] at hsum
      omega
    have hrich_j : c ≤ diffPairCount S (v j) := (Finset.mem_filter.mp (hv_rich j)).2
    rw [← hT_card]
    omega
  have htotal_le :
      graphCutEdgeCount (multiHypercubeF2 ℓ (b + 1)) A Aᶜ ≤ (b + 1) * (m - 2 * c) := by
    rw [hcut_dir]
    calc ∑ j : Fin (b + 1), ∑ i : Fin ℓ,
            ((sliceS i).filter fun y ↦ y + Pi.single j 1 ∉ sliceS i).card
        ≤ ∑ _j : Fin (b + 1), (m - 2 * c) := Finset.sum_le_sum fun j _ ↦ hdir_le j
      _ = (b + 1) * (m - 2 * c) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have h1m : 1 ≤ m := hm
  have h1c : 1 ≤ c := hc
  have h1n : 1 ≤ n := hn
  have h1b : 1 ≤ b := hb
  have h1d : 1 ≤ d := hd
  omega

/-- Real-threshold form of Proposition `manyrichdiff` (obtained by replacing $c > 0$ with
$\lceil c \rceil$). -/
theorem manyrichdiff_real {m b d n : ℕ} {c : ℝ} (hm : 1 ≤ m) (hb : 1 ≤ b) (hc : 0 < c)
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hdb : d < b)
    (hres : 2 ^ d ≤ leastAbsResidue (2 ^ (b + 1)) m)
    {S : Finset (Fin n → ZMod 2)} (hScard : S.card = m)
    (hrich : 2 ^ b ≤ ((Finset.univ.erase (0 : Fin n → ZMod 2)).filter
      (fun v ↦ c ≤ (diffPairCount S v : ℝ))).card) :
    (2 : ℝ) ^ d * ((b : ℝ) + 1 - (d : ℝ)) ≤ ((b : ℝ) + 1) * ((m : ℝ) - 2 * c) := by
  let cn : ℕ := Nat.ceil c
  have hcn_pos : 1 ≤ cn := Nat.ceil_pos.mpr hc
  have hcn_ge : c ≤ (cn : ℝ) := Nat.le_ceil c
  have hfilter_eq : ((Finset.univ.erase (0 : Fin n → ZMod 2)).filter
      (fun v ↦ c ≤ (diffPairCount S v : ℝ))) =
      ((Finset.univ.erase (0 : Fin n → ZMod 2)).filter
      (fun v ↦ cn ≤ diffPairCount S v)) := by
    ext v
    simp only [Finset.mem_filter, cn, Nat.ceil_le]
  rw [hfilter_eq] at hrich
  have hnat := manyrichdiff hm hb hcn_pos hd hn hdb hres hScard hrich
  have hle_R : ((2 ^ d * (b + 1 - d) : ℕ) : ℝ) ≤ (((b + 1) * (m - 2 * cn) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have h2cn_le : 2 * cn ≤ m := by
    have hne : ((Finset.univ.erase (0 : Fin n → ZMod 2)).filter
        (fun v ↦ cn ≤ diffPairCount S v)).Nonempty := by
      rw [← Finset.card_pos]
      have hpow : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      omega
    obtain ⟨v, hv⟩ := hne
    have hv_ge : cn ≤ diffPairCount S v := (Finset.mem_filter.mp hv).2
    have hv_le := two_mul_diffPairCount_le_card S v
    omega
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega : d ≤ b + 1),
    Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub h2cn_le, Nat.cast_mul, Nat.cast_ofNat] at hle_R
  have hsub_le : (m : ℝ) - 2 * (cn : ℝ) ≤ (m : ℝ) - 2 * c := by linarith
  have hmul_le := mul_le_mul_of_nonneg_left hsub_le (by positivity : (0 : ℝ) ≤ (b : ℝ) + 1)
  exact hle_R.trans hmul_le

/-! ### Main Additive-Energy Upper Bound (`energybound`) -/

private theorem two_rpow_le_one_add_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 : ℝ) ^ x ≤ 1 + x := by
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2)]
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (sub_nonneg.mpr hx1) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero,
    Real.exp_log (by positivity : (0 : ℝ) < 2)] at hconv
  rw [mul_comm (Real.log 2) x]
  linarith

private theorem two_pow_floor_mul_le_rpow_sub {x : ℝ} {b : ℕ} (hx1 : 1 ≤ x)
    (hxb : (Nat.floor x : ℝ) + 1 ≤ (b : ℝ)) :
    (2 : ℝ) ^ (x - 1) * ((b : ℝ) + 2 - x) ≤
      (2 : ℝ) ^ (Nat.floor x) * ((b : ℝ) + 1 - (Nat.floor x : ℝ)) := by
  let d : ℕ := Nat.floor x
  let r : ℝ := x - (d : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)
  have h2r : (2 : ℝ) ^ r ≤ 1 + r := two_rpow_le_one_add_of_mem_Icc hr0 hr1.le
  have ht : (2 : ℝ) ≤ (b : ℝ) + 1 - (d : ℝ) := by dsimp [d]; linarith
  have hquad : (1 + r) / 2 * ((b : ℝ) + 2 - x) ≤ (b : ℝ) + 1 - (d : ℝ) := by
    have hx_eq : x = (d : ℝ) + r := by dsimp [r]; ring
    rw [hx_eq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1.le) (show 0 ≤ (b : ℝ) - (d : ℝ) - r by linarith)]
  have hpow_eq : (2 : ℝ) ^ (x - 1) = (2 : ℝ) ^ d * ((2 : ℝ) ^ r / 2) := by
    have hexp : x - 1 = (d : ℝ) + r + (-1 : ℝ) := by dsimp [r]; ring
    rw [hexp, Real.rpow_add (by positivity), Real.rpow_add (by positivity), Real.rpow_natCast,
      Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]
  rw [hpow_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpos_rhs : 0 ≤ (b : ℝ) + 2 - x := by
    have : x < (d : ℝ) + 1 := Nat.lt_floor_add_one x
    linarith
  calc ((2 : ℝ) ^ r / 2) * ((b : ℝ) + 2 - x)
      ≤ ((1 + r) / 2) * ((b : ℝ) + 2 - x) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2r (by norm_num)) hpos_rhs
    _ ≤ (b : ℝ) + 1 - (d : ℝ) := hquad

private theorem energybound_richSet_lt {n k b d : ℕ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hb_pos : 1 ≤ b) (hd_pos : 1 ≤ d) (hn_pos : 1 ≤ n) (hdb : d < b)
    (hd_eq : d = Nat.floor (α * (k : ℝ))) (hdk : 1 ≤ α * (k : ℝ))
    (hb_ge : (α + ε) * (k : ℝ) ≤ (b : ℝ)) {S : Finset (Fin n → ZMod 2)}
    (hm_lo : 2 ^ k ≤ S.card) (hres_d : 2 ^ d ≤ leastAbsResidue (2 ^ (b + 1)) S.card)
    (hc_pos : 0 < (S.card : ℝ) / 2 - (ε / (4 * (α + ε))) * (2 : ℝ) ^ (α * (k : ℝ))) :
    ((Finset.univ.erase (0 : Fin n → ZMod 2)).filter
      (fun v ↦ (S.card : ℝ) / 2 - (ε / (4 * (α + ε))) * (2 : ℝ) ^ (α * (k : ℝ)) ≤
        (diffPairCount S v : ℝ))).card < 2 ^ b := by
  subst hd_eq
  by_contra hge
  push Not at hge
  have hm_ge_1 : 1 ≤ S.card := Nat.one_le_two_pow.trans hm_lo
  have hmany := manyrichdiff_real hm_ge_1 hb_pos hc_pos hd_pos hn_pos hdb hres_d rfl hge
  have hpow_d := two_pow_floor_mul_le_rpow_sub (x := α * (k : ℝ)) (b := b) hdk
    (by exact_mod_cast Nat.succ_le_of_lt hdb)
  have hm_sub : (S.card : ℝ) -
      2 * ((S.card : ℝ) / 2 - (ε / (4 * (α + ε))) * (2 : ℝ) ^ (α * (k : ℝ))) =
      (2 : ℝ) ^ (α * (k : ℝ) - 1) * (ε / (α + ε)) := by
    have hrpow_split : (2 : ℝ) ^ (α * (k : ℝ)) = 2 * (2 : ℝ) ^ (α * (k : ℝ) - 1) := by
      have hexp : α * (k : ℝ) = 1 + (α * (k : ℝ) - 1) := by ring
      conv_lhs => rw [hexp, Real.rpow_add (by positivity), Real.rpow_one]
    rw [hrpow_split]
    field_simp [show α + ε ≠ 0 by linarith]
    ring
  rw [hm_sub] at hmany
  have htrans := hpow_d.trans hmany
  have hpos_pow : 0 < (2 : ℝ) ^ (α * (k : ℝ) - 1) := by positivity
  have hdiv : (b : ℝ) + 2 - α * (k : ℝ) ≤ ((b : ℝ) + 1) * (ε / (α + ε)) := by
    have hfactor : ((b : ℝ) + 1) * ((2 : ℝ) ^ (α * (k : ℝ) - 1) * (ε / (α + ε))) =
        (2 : ℝ) ^ (α * (k : ℝ) - 1) * (((b : ℝ) + 1) * (ε / (α + ε))) := by ring
    rw [hfactor] at htrans
    exact le_of_mul_le_mul_left htrans hpos_pow
  have hαε_pos : 0 < α + ε := by linarith
  have hmul : ((b : ℝ) + 2 - α * (k : ℝ)) * (α + ε) ≤ ((b : ℝ) + 1) * ε := by
    have h := mul_le_mul_of_nonneg_right hdiv hαε_pos.le
    have hsimp : ((b : ℝ) + 1) * (ε / (α + ε)) * (α + ε) = ((b : ℝ) + 1) * ε := by
      field_simp [hαε_pos.ne']
    linarith
  nlinarith

private theorem energybound_sum_sq_le {n k b : ℕ} {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hbk : b + 1 ≤ k) (hkn : k < n) (hb_le : (b : ℝ) ≤ (α + ε) * (k : ℝ) + 1)
    {S : Finset (Fin n → ZMod 2)} (hm_lo : 2 ^ k ≤ S.card) (hm_hi : S.card ≤ 2 ^ (k + 1))
    (hc_pos : 0 < (S.card : ℝ) / 2 - (ε / (4 * (α + ε))) * (2 : ℝ) ^ (α * (k : ℝ)))
    (hrich_lt : ((Finset.univ.erase (0 : Fin n → ZMod 2)).filter
      (fun v ↦ (S.card : ℝ) / 2 - (ε / (4 * (α + ε))) * (2 : ℝ) ^ (α * (k : ℝ)) ≤
        (diffPairCount S v : ℝ))).card < 2 ^ b) :
    (Finset.addEnergy S S : ℝ) ≤
      (S.card : ℝ) ^ 3 - (ε / ((2 : ℝ) ^ (α + 1) * (α + ε))) * (S.card : ℝ) ^ (2 + α) +
        (ε / (α + ε)) * (S.card : ℝ) ^ (1 + 2 * α + ε) + (S.card : ℝ) ^ 2 := by
  let m : ℕ := S.card
  let c : ℝ := (m : ℝ) / 2 - (ε / (4 * (α + ε))) * (2 : ℝ) ^ (α * (k : ℝ))
  have hm_ge_1 : 1 ≤ m := Nat.one_le_two_pow.trans hm_lo
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge_1
  have hc_lt : c < (m : ℝ) / 2 := by
    have : 0 < (ε / (4 * (α + ε))) * (2 : ℝ) ^ (α * (k : ℝ)) := by positivity
    dsimp [c]; linarith
  let ι := {v : Fin n → ZMod 2 // v ≠ 0}
  have hι_card : Fintype.card ι = 2 ^ n - 1 := by
    have hbij : Fintype.card ι = (Finset.univ.erase (0 : Fin n → ZMod 2)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_of_bijective
        (f := fun v : ι ↦ (⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩⟩ :
          ↥(Finset.univ.erase (0 : Fin n → ZMod 2))))
        ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h),
         fun y ↦ ⟨⟨y.1, Finset.ne_of_mem_erase y.2⟩, rfl⟩⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  have hα'_le : 2 ^ b ≤ Fintype.card ι := by
    rw [hι_card]
    have h2bn : 2 ^ (b + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have h2b1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
    omega
  have h_large : (Finset.univ.filter (fun v : ι ↦ c < (diffPairCount S v.1 : ℝ))).card ≤ 2 ^ b := by
    have hcard_le : (Finset.univ.filter (fun v : ι ↦ c < (diffPairCount S v.1 : ℝ))).card ≤
        ((Finset.univ.erase (0 : Fin n → ZMod 2)).filter
          (fun v ↦ c ≤ (diffPairCount S v : ℝ))).card := by
      refine Finset.card_le_card_of_injOn (fun v ↦ v.1) (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h)
      rw [Finset.mem_coe, Finset.mem_filter] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, hv.2.le⟩
    exact hcard_le.trans hrich_lt.le
  have hsum_sq := sum_sq_le_of_bounded_and_large_count
    (fun v : ι ↦ (diffPairCount S v.1 : ℝ)) (α' := 2 ^ b) (M₁ := c) (M := (m : ℝ) / 2)
    hc_pos hc_lt (fun _ ↦ Nat.cast_nonneg _) (fun v ↦ by
      have h2 : (2 * diffPairCount S v.1 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast two_mul_diffPairCount_le_card S v.1
      linarith)
    h_large hα'_le
  have hsum_pv_eq : (∑ v : ι, (diffPairCount S v.1 : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    have hsub : (∑ v : ι, (diffPairCount S v.1 : ℝ)) =
        ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), (diffPairCount S v : ℝ) := by
      refine Finset.sum_bij (fun v _ ↦ v.1)
        (fun v _ ↦ Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, Finset.ne_of_mem_erase hy⟩,
          Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsub]
    have hnat : (∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), (diffPairCount S v : ℝ)) =
        (m.choose 2 : ℝ) := by exact_mod_cast sum_diffPairCount_eq_choose S
    rw [hnat]
    have h2 : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]
      rcases Nat.even_or_odd' m with ⟨r, hr | hr⟩ <;> rw [hr]
      · have : 2 * r * (2 * r - 1) = 2 * (r * (2 * r - 1)) := by ring
        omega
      · have : (2 * r + 1) * (2 * r + 1 - 1) = 2 * ((2 * r + 1) * r) := by simp; ring
        omega
    have h2R : (2 : ℝ) * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      have hcast : ((2 * m.choose 2 : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hm_ge_1, Nat.cast_one] at hcast
      exact hcast
    linarith
  have hsum_pv_sq_eq : (∑ v : ι, (diffPairCount S v.1 : ℝ) ^ 2) =
      ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2), (diffPairCount S v : ℝ) ^ 2 :=
    Finset.sum_bij (fun v _ ↦ v.1) (fun v _ ↦ Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ⟨⟨y, Finset.ne_of_mem_erase hy⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsum_pv_eq, hsum_pv_sq_eq] at hsum_sq
  have hsq_le_alg :
      ((2 ^ b : ℕ) : ℝ) * ((m : ℝ) / 2) ^ 2 +
        ((m : ℝ) * ((m : ℝ) - 1) / 2 - ((2 ^ b : ℕ) : ℝ) * ((m : ℝ) / 2)) * c ≤
      (m : ℝ) ^ 3 / 4 - (ε / (8 * (α + ε))) * (m : ℝ) ^ 2 * (2 : ℝ) ^ (α * (k : ℝ)) +
        (ε / (8 * (α + ε))) * (m : ℝ) * (2 : ℝ) ^ (α * (k : ℝ) + (b : ℝ)) := by
    have hlin_le : (m : ℝ) * ((m : ℝ) - 1) / 2 - ((2 ^ b : ℕ) : ℝ) * ((m : ℝ) / 2) ≤
        (m : ℝ) ^ 2 / 2 - ((2 ^ b : ℕ) : ℝ) * ((m : ℝ) / 2) := by
      nlinarith
    have h1 : ((2 ^ b : ℕ) : ℝ) * ((m : ℝ) / 2) ^ 2 +
        ((m : ℝ) * ((m : ℝ) - 1) / 2 - ((2 ^ b : ℕ) : ℝ) * ((m : ℝ) / 2)) * c ≤
        ((2 ^ b : ℕ) : ℝ) * ((m : ℝ) / 2) ^ 2 +
          ((m : ℝ) ^ 2 / 2 - ((2 ^ b : ℕ) : ℝ) * ((m : ℝ) / 2)) * c :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hlin_le (hc_pos.le : 0 ≤ c))
    have hpow_b : ((2 ^ b : ℕ) : ℝ) * (2 : ℝ) ^ (α * (k : ℝ)) =
        (2 : ℝ) ^ (α * (k : ℝ) + (b : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) b,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 2), add_comm]
    have hc_eq : ((2 ^ b : ℕ) : ℝ) * ((m : ℝ) / 2) ^ 2 +
        ((m : ℝ) ^ 2 / 2 - ((2 ^ b : ℕ) : ℝ) * ((m : ℝ) / 2)) * c =
        (m : ℝ) ^ 3 / 4 - (ε / (8 * (α + ε))) * (m : ℝ) ^ 2 * (2 : ℝ) ^ (α * (k : ℝ)) +
          (ε / (8 * (α + ε))) * (m : ℝ) * (((2 ^ b : ℕ) : ℝ) * (2 : ℝ) ^ (α * (k : ℝ))) := by
      dsimp [c]; field_simp [show α + ε ≠ 0 by linarith]; ring
    rw [hpow_b] at hc_eq
    linarith
  have hm_alpha : (m : ℝ) ^ α / (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (α * (k : ℝ)) := by
    have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) + 1) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one, Real.rpow_natCast]
      have : (m : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hm_hi
      rw [pow_succ] at this
      linarith
    have hrpow : (m : ℝ) ^ α ≤ ((2 : ℝ) ^ ((k : ℝ) + 1)) ^ α :=
      Real.rpow_le_rpow hm_pos.le hm_le_pow hα.le
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)] at hrpow
    have hexp : ((k : ℝ) + 1) * α = α * (k : ℝ) + α := by ring
    rw [hexp, Real.rpow_add (by positivity : (0 : ℝ) < 2),
      ← div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ α)] at hrpow
    exact hrpow
  have hm_2ae : (2 : ℝ) ^ (α * (k : ℝ) + (b : ℝ)) ≤ 2 * (m : ℝ) ^ (2 * α + ε) := by
    have hpow1 : (2 : ℝ) ^ (α * (k : ℝ) + (b : ℝ)) ≤
        (2 : ℝ) ^ ((2 * α + ε) * (k : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hpow2 : (2 : ℝ) ^ ((2 * α + ε) * (k : ℝ) + 1) =
        2 * ((2 : ℝ) ^ k) ^ (2 * α + ε) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one, ← Real.rpow_natCast (2 : ℝ) k,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), mul_comm (k : ℝ) (2 * α + ε), mul_comm]
    have hpow3 : ((2 : ℝ) ^ k) ^ (2 * α + ε) ≤ (m : ℝ) ^ (2 * α + ε) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm_lo) (by positivity)
    linarith
  have hE_eq : (Finset.addEnergy S S : ℝ) =
      (m : ℝ) ^ 2 + 4 * ∑ v ∈ Finset.univ.erase (0 : Fin n → ZMod 2),
        (diffPairCount S v : ℝ) ^ 2 := by
    exact_mod_cast addEnergy_eq_card_sq_add_four_sum S
  have hstep := hsum_sq.trans hsq_le_alg
  have h4 : (ε / ((2 : ℝ) ^ (α + 1) * (α + ε))) * (m : ℝ) ^ (2 + α) ≤
      4 * ((ε / (8 * (α + ε))) * (m : ℝ) ^ 2 * (2 : ℝ) ^ (α * (k : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hm_alpha
      (by positivity : 0 ≤ 4 * (ε / (8 * (α + ε))) * (m : ℝ) ^ 2)
    have hC1_eq : 4 * (ε / (8 * (α + ε))) * (m : ℝ) ^ 2 * ((m : ℝ) ^ α / (2 : ℝ) ^ α) =
        (ε / ((2 : ℝ) ^ (α + 1) * (α + ε))) * (m : ℝ) ^ (2 + α) := by
      have hp1 : (m : ℝ) ^ 2 * (m : ℝ) ^ α = (m : ℝ) ^ (2 + α) := by
        rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_add hm_pos]; push_cast; rfl
      have hp2 : (2 : ℝ) ^ (α + 1) = (2 : ℝ) ^ α * 2 := by
        rw [Real.rpow_add (by positivity : (0 : ℝ) < 2), Real.rpow_one]
      rw [← mul_div_assoc, mul_assoc _ ((m : ℝ) ^ 2), hp1, hp2]
      field_simp [show α + ε ≠ 0 by linarith]; ring
    exact hC1_eq.symm.trans_le (hmul.trans_eq (by ring))
  have h5 : 4 * ((ε / (8 * (α + ε))) * (m : ℝ) * (2 : ℝ) ^ (α * (k : ℝ) + (b : ℝ))) ≤
      (ε / (α + ε)) * (m : ℝ) ^ (1 + 2 * α + ε) := by
    have hmul := mul_le_mul_of_nonneg_left hm_2ae
      (by positivity : 0 ≤ 4 * ((ε / (8 * (α + ε))) * (m : ℝ)))
    have hp1 : (m : ℝ) * (m : ℝ) ^ (2 * α + ε) = (m : ℝ) ^ (1 + 2 * α + ε) := by
      conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos, add_assoc]
    calc 4 * ((ε / (8 * (α + ε))) * (m : ℝ) * (2 : ℝ) ^ (α * (k : ℝ) + (b : ℝ)))
        = 4 * ((ε / (8 * (α + ε))) * (m : ℝ)) * (2 : ℝ) ^ (α * (k : ℝ) + (b : ℝ)) := by ring
      _ ≤ 4 * ((ε / (8 * (α + ε))) * (m : ℝ)) * (2 * (m : ℝ) ^ (2 * α + ε)) := hmul
      _ = (ε / (α + ε)) * ((m : ℝ) * (m : ℝ) ^ (2 * α + ε)) := by
          field_simp [show α + ε ≠ 0 by linarith]; ring
      _ = (ε / (α + ε)) * (m : ℝ) ^ (1 + 2 * α + ε) := by rw [hp1]
  linarith

private theorem energybound_absorb_errors {α ε C₁ C₂ m : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (h1ae : 0 < 1 - α - ε) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hm_pos : 0 < m)
    (hM1 : (3 / C₁) ^ (1 / ε) ≤ m) (hM2 : (3 * C₂ / C₁) ^ (1 / (1 - α - ε)) ≤ m)
    (hM3 : (3 / C₁) ^ (1 / α) ≤ m) :
    m ^ (2 + α - ε) + C₂ * m ^ (1 + 2 * α + ε) + m ^ 2 ≤ C₁ * m ^ (2 + α) := by
  have h1_err : m ^ (2 + α - ε) ≤ (C₁ / 3) * m ^ (2 + α) := by
    have hpow := Real.rpow_le_rpow (by positivity) hM1 hε.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ 3 / C₁), one_div_mul_cancel hε.ne', Real.rpow_one]
      at hpow
    have hm_split : m ^ (2 + α) = m ^ (2 + α - ε) * m ^ ε := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    rw [hm_split]
    have hpos_r : 0 ≤ m ^ (2 + α - ε) := by positivity
    have h1 : 1 ≤ (C₁ / 3) * m ^ ε := by
      rw [← div_le_iff₀' (by positivity : 0 < C₁ / 3)]
      calc 1 / (C₁ / 3) = 3 / C₁ := by field_simp
        _ ≤ m ^ ε := hpow
    nlinarith
  have h2_err : C₂ * m ^ (1 + 2 * α + ε) ≤ (C₁ / 3) * m ^ (2 + α) := by
    have hpow := Real.rpow_le_rpow (by positivity) hM2 h1ae.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ 3 * C₂ / C₁), one_div_mul_cancel h1ae.ne',
      Real.rpow_one] at hpow
    have hm_split : m ^ (2 + α) = m ^ (1 + 2 * α + ε) * m ^ (1 - α - ε) := by
      rw [← Real.rpow_add hm_pos]; congr 1; ring
    rw [hm_split]
    have hpos_r : 0 ≤ m ^ (1 + 2 * α + ε) := by positivity
    have h1 : C₂ ≤ (C₁ / 3) * m ^ (1 - α - ε) := by
      rw [← div_le_iff₀' (by positivity : 0 < C₁ / 3)]
      calc C₂ / (C₁ / 3) = 3 * C₂ / C₁ := by field_simp
        _ ≤ m ^ (1 - α - ε) := hpow
    nlinarith
  have h3_err : m ^ 2 ≤ (C₁ / 3) * m ^ (2 + α) := by
    have hpow := Real.rpow_le_rpow (by positivity) hM3 hα.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ 3 / C₁), one_div_mul_cancel hα.ne', Real.rpow_one]
      at hpow
    have hm_split : m ^ (2 + α) = m ^ 2 * m ^ α := by
      rw [← Real.rpow_natCast m 2, ← Real.rpow_add hm_pos]; push_cast; rfl
    rw [hm_split]
    have hpos_r : 0 ≤ m ^ 2 := by positivity
    have h1 : 1 ≤ (C₁ / 3) * m ^ α := by
      rw [← div_le_iff₀' (by positivity : 0 < C₁ / 3)]
      calc 1 / (C₁ / 3) = 3 / C₁ := by field_simp
        _ ≤ m ^ α := hpow
    nlinarith
  linarith

/-- **Proposition `energybound`**: Fix $\frac{1}{2} \le \alpha < 1$ and $\varepsilon > 0$ with
$\alpha + \varepsilon < 1$. There exists $m_0 \ge 1$ such that for all integers $1 \le k < n$
and any $S \subseteq \mathbb{F}_2^n$ with $m_0 \le |S| = m \in [2^k, 2^{k + 1}]$ and
$r_{2^{\lceil (\alpha + \varepsilon) k \rceil}}(m) \ge 2^{\alpha k}$, we have
$E(S) \le m^3 - m^{2 + \alpha - \varepsilon}$. -/
theorem energybound {α ε : ℝ} (hα1 : 1 / 2 ≤ α) (hα2 : α < 1) (hε : 0 < ε)
    (hαε : α + ε < 1) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ {n k : ℕ}, 1 ≤ k → k < n →
      ∀ S : Finset (Fin n → ZMod 2),
        m₀ ≤ S.card → 2 ^ k ≤ S.card → S.card ≤ 2 ^ (k + 1) →
        (2 : ℝ) ^ (α * (k : ℝ)) ≤
          (leastAbsResidue (2 ^ Nat.ceil ((α + ε) * (k : ℝ))) S.card : ℝ) →
        (Finset.addEnergy S S : ℝ) ≤
          (S.card : ℝ) ^ 3 - (S.card : ℝ) ^ (2 + α - ε) := by
  let C₁ : ℝ := ε / ((2 : ℝ) ^ (α + 1) * (α + ε))
  let C₂ : ℝ := ε / (α + ε)
  have hα_pos : 0 < α := by linarith
  have hαε_pos : 0 < α + ε := by linarith
  have h1m_pos : 0 < 1 - (α + ε) := by linarith
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  let M : ℝ := max ((3 / C₁) ^ (1 / ε))
    (max ((3 * C₂ / C₁) ^ (1 / (1 - α - ε))) ((3 / C₁) ^ (1 / α)))
  let K₀ : ℕ := max (Nat.ceil (2 / (1 - (α + ε)) + 2)) (Nat.ceil (max M 1))
  have hK₀_ge2 : 2 ≤ K₀ := by
    have hge2 : 2 / (1 - (α + ε)) + 2 ≤ (K₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
    have : (2 : ℝ) ≤ (K₀ : ℝ) := by
      have : 0 < 2 / (1 - (α + ε)) := by positivity
      linarith
    exact_mod_cast this
  refine ⟨2 ^ (K₀ + 1), Nat.one_le_two_pow, fun {n k} hk hkn S hm₀ hm_lo hm_hi hres ↦ ?_⟩
  have hk_ge_K₀ : K₀ ≤ k := by
    have hpow : 2 ^ (K₀ + 1) ≤ 2 ^ (k + 1) := hm₀.trans hm_hi
    have hle := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
    omega
  have hm_ge_M : M ≤ (S.card : ℝ) := by
    have hpow : 2 ^ K₀ ≤ 2 ^ (K₀ + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ K₀)
    have hm_ge_2K₀ : (2 : ℝ) ^ K₀ ≤ (S.card : ℝ) := by exact_mod_cast hpow.trans hm₀
    have hK₀_le_2K₀ : (K₀ : ℝ) ≤ (2 : ℝ) ^ K₀ := by
      exact_mod_cast (Nat.lt_two_pow_self (n := K₀)).le
    have hM_le : M ≤ (K₀ : ℝ) :=
      (le_max_left M 1).trans ((Nat.le_ceil (max M 1)).trans (by exact_mod_cast le_max_right _ _))
    exact hM_le.trans (hK₀_le_2K₀.trans hm_ge_2K₀)
  let b : ℕ := Nat.ceil ((α + ε) * (k : ℝ))
  let d : ℕ := Nat.floor (α * (k : ℝ))
  have hk2 : 2 ≤ k := hK₀_ge2.trans hk_ge_K₀
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hb_pos : 1 ≤ b := Nat.ceil_pos.mpr (by positivity)
  have hbk : b + 1 ≤ k := by
    have hce : (b : ℝ) < (α + ε) * (k : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hK₀_bd : 2 / (1 - (α + ε)) + 2 ≤ (k : ℝ) := by
      have : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_K₀
      have : 2 / (1 - (α + ε)) + 2 ≤ (K₀ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
      linarith
    have hmul : 2 ≤ (1 - (α + ε)) * (k : ℝ) - 2 * (1 - (α + ε)) := by
      have := mul_le_mul_of_nonneg_left hK₀_bd h1m_pos.le
      rw [mul_add, mul_div_cancel₀ _ h1m_pos.ne'] at this
      linarith
    have hlt_k : (b : ℝ) + 1 < (k : ℝ) := by nlinarith
    have : b + 1 < k := by exact_mod_cast hlt_k
    omega
  have hdk : 1 ≤ α * (k : ℝ) := by nlinarith
  have hd_pos : 1 ≤ d := Nat.floor_pos.mpr hdk
  have hdb : d < b := by
    have h1 : (d : ℝ) ≤ α * (k : ℝ) := Nat.floor_le (by positivity)
    have h2 : (α + ε) * (k : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
    have hlt : (d : ℝ) < (b : ℝ) := by nlinarith
    exact_mod_cast hlt
  have hres_d : 2 ^ d ≤ leastAbsResidue (2 ^ (b + 1)) S.card := by
    have hmono : (leastAbsResidue (2 ^ b) S.card : ℝ) ≤
        (leastAbsResidue (2 ^ (b + 1)) S.card : ℝ) := by
      exact_mod_cast leastAbsResidue_two_pow_mono (Nat.le_succ b) (S.card : ℤ)
    have h1 : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (α * (k : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
    exact_mod_cast h1.trans (hres.trans hmono)
  have hc_pos : 0 < (S.card : ℝ) / 2 - (ε / (4 * (α + ε))) * (2 : ℝ) ^ (α * (k : ℝ)) := by
    have h2ak : (2 : ℝ) ^ (α * (k : ℝ)) ≤ (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast (2 : ℝ) k]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hm_ge_2k : (2 : ℝ) ^ k ≤ (S.card : ℝ) := by exact_mod_cast hm_lo
    have hcoef : ε / (4 * (α + ε)) < 1 / 4 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have : (ε / (4 * (α + ε))) * (2 : ℝ) ^ (α * (k : ℝ)) < (S.card : ℝ) / 4 := by
      have hpos_pow : 0 < (2 : ℝ) ^ (α * (k : ℝ)) := by positivity
      nlinarith
    linarith
  have hrich_lt := energybound_richSet_lt hα_pos hε hb_pos hd_pos (by omega) hdb rfl hdk
    (Nat.le_ceil _) hm_lo hres_d hc_pos
  have hE_main := energybound_sum_sq_le hα_pos hε hbk hkn
    (Nat.ceil_lt_add_one (by positivity)).le hm_lo hm_hi hc_pos hrich_lt
  have herr := energybound_absorb_errors hα_pos hε (by linarith) hC₁_pos hC₂_pos
    (by exact_mod_cast Nat.one_le_two_pow.trans hm_lo)
    ((le_max_left _ _).trans hm_ge_M)
    (((le_max_left _ _).trans (le_max_right _ _)).trans hm_ge_M)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hm_ge_M)
  change (Finset.addEnergy S S : ℝ) ≤
    (S.card : ℝ) ^ 3 - C₁ * (S.card : ℝ) ^ (2 + α) + C₂ * (S.card : ℝ) ^ (1 + 2 * α + ε) +
      (S.card : ℝ) ^ 2 at hE_main
  linarith

end Papers.arxiv_2305_05632
