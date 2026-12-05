module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov, "Infinite Primes From Integer
   Partitions", arXiv:2311.03322 (v1), https://arxiv.org/abs/2311.03322. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2311_03322.Bijection

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Lower Bound on the Prime Counting Function and Infinitude of Primes

This module formalizes Section 3 and the main infinitude-of-primes deduction of Anton Shakov's
*Infinite Primes From Integer Partitions* (`arXiv:2311.03322v1`), proving monotonicity of
$\mathcal{F}^{-1}$ on Ferrers diagrams, counting subfigures of rectangular diagrams, deducing the
explicit lower bound
$$\pi(x) \ge \frac{\lfloor \lg x \rfloor}{\lg(\lfloor \lg x \rfloor + 1)}$$
for all $x > 0$, and deriving the infinitude of prime numbers as $x \to \infty$.

## Main declarations

- `Papers.arxiv_2311_03322.ferrersInv_mono`, `Papers.arxiv_2311_03322.ferrersInv_strictMono`:
  monotonicity and strict monotonicity of $\mathcal{F}^{-1}$ with respect to Ferrers diagram
  containment.
- `Papers.arxiv_2311_03322.ncard_Iic_rectangle`: the number of distinct subfigures of an
  $i \times j$ rectangular Ferrers diagram is $\binom{i + j}{j}$.
- `Papers.arxiv_2311_03322.ferrers_le_rectangle_of_le_floor`: every $n \le \lfloor x \rfloor$
  satisfies $\mathcal{F}(n) \le \mathrm{rectangle}\,\lfloor \lg x \rfloor\,\pi(x)$.
- `Papers.arxiv_2311_03322.natFloor_le_choose_height_width`,
  `Papers.arxiv_2311_03322.choose_le_add_one_pow`,
  `Papers.arxiv_2311_03322.two_pow_natFloor_logb_le_add_one_pow`: combinatorial inequalities
  $2^h \le \lfloor x \rfloor \le \binom{h + w}{w} \le (h + 1)^w$.
- `Papers.arxiv_2311_03322.primeCounting_ge_div_logb`: the main lower bound
  $\pi(x) \ge \lfloor \lg x \rfloor / \lg(\lfloor \lg x \rfloor + 1)$ for all $x > 0$.
- `Papers.arxiv_2311_03322.tendsto_ferrers_primeCounting_bound`,
  `Papers.arxiv_2311_03322.tendsto_primeCounting_floor_atTop`,
  `Papers.arxiv_2311_03322.infinite_primes`: unboundedness of the lower bound as $x \to \infty$
  and the resulting proof that there are infinitely many primes.

## Source correspondence

- `main.tex`, Section 3 (Lemma 1): `ferrersInv_mono`,
  `ferrersInv_strictMono`.
- `main.tex`, Section 3 (Lemma 2):
  `ncard_Iic_rectangle`.
- `main.tex`, Section 3 (Theorem 1, Eq. (2)):
  `two_pow_height_le`, `height_ferrers_le_natFloor_logb`, `nthPrime_width_le`,
  `width_ferrers_le_primeCounting`, `ferrers_le_rectangle_of_le_floor`,
  `natFloor_le_choose_height_width`, `choose_le_add_one_pow`,
  `two_pow_natFloor_logb_le_add_one_pow`, and `primeCounting_ge_div_logb`.
- `main.tex`, Abstract and Section 1:
  `tendsto_ferrers_primeCounting_bound`, `tendsto_primeCounting_floor_atTop`, `infinite_primes`.
-/

@[expose] public section

namespace Papers.arxiv_2311_03322

/-! ### Monotonicity of $\mathcal{F}^{-1}$ on Ferrers Diagrams (Lemma 1) -/

private theorem list_prod_le_of_prefix :
    ∀ {L₁ L₂ : List ℕ} (hlen : L₁.length ≤ L₂.length),
      (∀ x ∈ L₂, 1 ≤ x) →
      (∀ (i : ℕ) (hi : i < L₁.length), L₁[i] ≤ L₂[i]'(hi.trans_le hlen)) →
      L₁.prod ≤ L₂.prod
  | [], [], _, _, _ => le_rfl
  | [], b :: ys, _, hpos, _ => by
      have hb : 1 ≤ b := hpos b List.mem_cons_self
      have hys : 1 ≤ ys.prod :=
        list_prod_le_of_prefix (L₁ := []) (Nat.zero_le _)
          (fun y hy ↦ hpos y (List.mem_cons_of_mem b hy))
          fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
      simpa using Nat.mul_le_mul hb hys
  | a :: xs, b :: ys, hlen, hpos, hle => by
      have hab : a ≤ b := hle 0 (Nat.zero_lt_succ _)
      have hlen' : xs.length ≤ ys.length := Nat.succ_le_succ_iff.mp hlen
      have hpos' : ∀ y ∈ ys, 1 ≤ y := fun y hy ↦ hpos y (List.mem_cons_of_mem b hy)
      have hle' : ∀ (i : ℕ) (hi : i < xs.length), xs[i] ≤ ys[i]'(hi.trans_le hlen') := by
        intro i hi
        exact hle (i + 1) (Nat.succ_lt_succ hi)
      simpa using Nat.mul_le_mul hab (list_prod_le_of_prefix hlen' hpos' hle')

/-- Lemma 1: if $f \subseteq g$ as Ferrers diagrams, then
$\mathcal{F}^{-1}(f) \le \mathcal{F}^{-1}(g)$. -/
theorem ferrersInv_mono : Monotone ferrersInv := by
  intro f g hfg
  obtain ⟨hlen, hrow⟩ := le_iff_rowLens.mp hfg
  change (ferrersInv f : ℕ) ≤ (ferrersInv g : ℕ)
  rw [coe_ferrersInv, coe_ferrersInv]
  refine list_prod_le_of_prefix (by simpa using hlen) ?_ ?_
  · intro p hp
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    exact (Nat.prime_nth_prime (k - 1)).one_lt.le
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have hfk : 0 < f.rowLens[i] := f.pos_of_mem_rowLens _ (List.getElem_mem hi)
    have hle_i : f.rowLens[i] ≤ g.rowLens[i]'(hi.trans_le hlen) := hrow i hi
    rcases eq_or_lt_of_le hle_i with heq | hlt
    · simp [heq]
    · have hsub : f.rowLens[i] - 1 < g.rowLens[i]'(hi.trans_le hlen) - 1 := by omega
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime hsub).le

/-- Strict version of Lemma 1: if $f \subset g$ properly, then
$\mathcal{F}^{-1}(f) < \mathcal{F}^{-1}(g)$. -/
theorem ferrersInv_strictMono : StrictMono ferrersInv := by
  intro f g hlt
  refine lt_of_le_of_ne (ferrersInv_mono hlt.le) fun heq ↦ hlt.ne ?_
  exact ferrersEquiv.symm.injective heq

/-! ### Subfigures of a Rectangular Ferrers Diagram (Lemma 2) -/

private def rectSubfigureToSubset (i j : ℕ) (μ : YoungDiagram) : Finset (Fin (i + j)) :=
  Finset.univ.image fun m : Fin i ↦
    ⟨min (μ.rowLen (i - 1 - m)) j + m, by omega⟩

private theorem rectSubfigureToSubset_strictMono (i j : ℕ) (μ : YoungDiagram) :
    StrictMono fun m : Fin i ↦
      (⟨min (μ.rowLen (i - 1 - m)) j + m, by omega⟩ : Fin (i + j)) := by
  intro m₁ m₂ hm
  simp only [Fin.mk_lt_mk]
  have hanti : μ.rowLen (i - 1 - m₁) ≤ μ.rowLen (i - 1 - m₂) :=
    μ.rowLen_anti (i - 1 - m₂) (i - 1 - m₁) (by omega)
  have hm' : (m₁ : ℕ) < (m₂ : ℕ) := hm
  omega

private theorem rectSubfigureToSubset_mem_powersetCard (i j : ℕ) (μ : YoungDiagram) :
    rectSubfigureToSubset i j μ ∈ Finset.powersetCard i (Finset.univ : Finset (Fin (i + j))) := by
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ _, ?_⟩
  rw [rectSubfigureToSubset,
    Finset.card_image_of_injective _ (rectSubfigureToSubset_strictMono i j μ).injective,
    Finset.card_univ, Fintype.card_fin]

private theorem strictMono_fin_eq_of_image_eq {n m : ℕ} {f g : Fin n → Fin m}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  by_contra hne
  have hex : ∃ k : ℕ, ∃ hk : k < n, f ⟨k, hk⟩ ≠ g ⟨k, hk⟩ := by
    by_contra hall
    push Not at hall
    apply hne
    funext ⟨k, hk⟩
    exact hall k hk
  let k₀ := Nat.find hex
  obtain ⟨hk₀, hneq₀⟩ := Nat.find_spec hex
  have hmin : ∀ k < k₀, ∀ hk : k < n, f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro k hk hkn
    by_contra hne'
    exact Nat.find_min hex hk ⟨hkn, hne'⟩
  have wlog_lt : ∀ (f₁ f₂ : Fin n → Fin m), StrictMono f₁ → StrictMono f₂ →
      Finset.univ.image f₁ = Finset.univ.image f₂ →
      (∀ k < k₀, ∀ hk : k < n, f₁ ⟨k, hk⟩ = f₂ ⟨k, hk⟩) →
      ¬ (f₁ ⟨k₀, hk₀⟩ < f₂ ⟨k₀, hk₀⟩) := by
    intro f₁ f₂ hf₁ hf₂ him₁₂ hmin₁₂ hlt
    have hmem : f₁ ⟨k₀, hk₀⟩ ∈ Finset.univ.image f₂ := by
      rw [← him₁₂]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨m', _, hm'⟩ := Finset.mem_image.mp hmem
    have hm'_lt : m' < ⟨k₀, hk₀⟩ := by
      by_contra hge
      have hle' : (⟨k₀, hk₀⟩ : Fin n) ≤ m' := not_lt.mp hge
      have hle_val : f₂ ⟨k₀, hk₀⟩ ≤ f₂ m' := hf₂.monotone hle'
      rw [hm'] at hle_val
      exact not_lt_of_ge hle_val hlt
    have heq_m' : f₁ m' = f₂ m' := hmin₁₂ m'.1 hm'_lt m'.2
    exact hf₁.injective.ne (ne_of_lt hm'_lt) (heq_m'.trans hm')
  rcases lt_trichotomy (f ⟨k₀, hk₀⟩) (g ⟨k₀, hk₀⟩) with hlt | heq | hgt
  · exact wlog_lt f g hf hg him hmin hlt
  · exact hneq₀ heq
  · exact wlog_lt g f hg hf him.symm (fun k hk hkn ↦ (hmin k hk hkn).symm) hgt

private theorem rectSubfigureToSubset_injOn (i j : ℕ) :
    Set.InjOn (rectSubfigureToSubset i j) (Set.Iic (rectangle i j)) := by
  intro μ₁ h₁ μ₂ h₂ heq
  simp only [Set.mem_Iic] at h₁ h₂
  rw [rectSubfigureToSubset, rectSubfigureToSubset] at heq
  have hfun := strictMono_fin_eq_of_image_eq (rectSubfigureToSubset_strictMono i j μ₁)
    (rectSubfigureToSubset_strictMono i j μ₂) heq
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  by_cases hr : r < i
  · let m : Fin i := ⟨i - 1 - r, by omega⟩
    have hm_eq := congrArg (fun f ↦ (f m : ℕ)) hfun
    dsimp only [m] at hm_eq
    have hr_idx : i - 1 - (i - 1 - r) = r := by omega
    rw [hr_idx] at hm_eq
    have hw₁ : μ₁.rowLen r ≤ j := (rowLen_le_width μ₁ r).trans (le_rectangle_iff.mp h₁).2
    have hw₂ : μ₂.rowLen r ≤ j := (rowLen_le_width μ₂ r).trans (le_rectangle_iff.mp h₂).2
    rw [Nat.min_eq_left hw₁, Nat.min_eq_left hw₂] at hm_eq
    omega
  · have hr' : i ≤ r := not_lt.mp hr
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le
          ((le_rectangle_iff.mp h₁).1.trans hr'),
        YoungDiagram.rowLen_eq_zero_of_colLen_le
          ((le_rectangle_iff.mp h₂).1.trans hr')]

private theorem orderEmb_ge_index {i m : ℕ} (e : Fin i ↪o Fin m) (k : Fin i) :
    (k : ℕ) ≤ (e k : ℕ) := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hk' : k < i := Nat.lt_of_succ_lt hk
      have hlt : (e ⟨k, hk'⟩).1 < (e ⟨k + 1, hk⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)

private theorem orderEmb_add_rem_lt {i m : ℕ} (e : Fin i ↪o Fin m) (k : Fin i) :
    (e k : ℕ) + (i - 1 - (k : ℕ)) < m := by
  obtain ⟨k, hk⟩ := k
  suffices ∀ d : ℕ, ∀ (k : ℕ) (hk : k < i), i - 1 - k = d → (e ⟨k, hk⟩).1 + d < m from
    this (i - 1 - k) k hk rfl
  intro d
  induction d with
  | zero =>
      intro k hk _
      have hlt : (e ⟨k, hk⟩).1 < m := (e ⟨k, hk⟩).isLt
      omega
  | succ d ih =>
      intro k hk hd
      have hk1 : k + 1 < i := by omega
      have hlt : (e ⟨k, hk⟩).1 < (e ⟨k + 1, hk1⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hih : (e ⟨k + 1, hk1⟩).1 + d < m := ih (k + 1) hk1 (by omega)
      omega

private theorem orderEmb_sub_antitone {i m : ℕ} (e : Fin i ↪o Fin m) :
    Antitone fun k : Fin i ↦
      (e ⟨i - 1 - (k : ℕ), by omega⟩ : ℕ) - (i - 1 - (k : ℕ)) := by
  intro k₁ k₂ hk
  have hk' : (k₁ : ℕ) ≤ (k₂ : ℕ) := hk
  let m₂ := i - 1 - (k₂ : ℕ)
  let m₁ := i - 1 - (k₁ : ℕ)
  have hm_le : m₂ ≤ m₁ := by omega
  suffices ∀ d : ℕ, ∀ (a b : ℕ) (ha : a < i) (hb : b < i),
      a ≤ b → b - a = d → (e ⟨a, ha⟩).1 - a ≤ (e ⟨b, hb⟩).1 - b from
    this (m₁ - m₂) m₂ m₁ (by omega) (by omega) hm_le rfl
  intro d
  induction d with
  | zero =>
      intro a b ha hb hab hd
      have heq : a = b := by omega
      subst heq
      exact le_rfl
  | succ d ih =>
      intro a b ha hb hab hd
      have ha1 : a + 1 < i := by omega
      have hlt : (e ⟨a, ha⟩).1 < (e ⟨a + 1, ha1⟩).1 :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a))
      have hge : a ≤ (e ⟨a, ha⟩).1 := orderEmb_ge_index e ⟨a, ha⟩
      have hstep : (e ⟨a, ha⟩).1 - a ≤ (e ⟨a + 1, ha1⟩).1 - (a + 1) := by omega
      exact hstep.trans (ih (a + 1) b ha1 hb (by omega) (by omega))

/-- Lemma 2: the number of distinct subfigures of an $i \times j$
rectangular Ferrers diagram is $\binom{i + j}{j}$. -/
theorem ncard_Iic_rectangle (i j : ℕ) :
    (Set.Iic (rectangle i j)).ncard = Nat.choose (i + j) j := by
  have himg : rectSubfigureToSubset i j '' Set.Iic (rectangle i j) =
      (Finset.powersetCard i (Finset.univ : Finset (Fin (i + j))) :
        Set (Finset (Fin (i + j)))) := by
    ext s
    simp only [Set.mem_image, Set.mem_Iic, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨μ, _, rfl⟩
      have hmem := rectSubfigureToSubset_mem_powersetCard i j μ
      rw [Finset.mem_powersetCard] at hmem
      exact hmem.2
    · intro hs
      let e : Fin i ↪o Fin (i + j) := s.orderEmbOfFin hs
      let r : Fin i → ℕ := fun k ↦
        (e ⟨i - 1 - (k : ℕ), by omega⟩ : ℕ) - (i - 1 - (k : ℕ))
      have hr_anti : Antitone r := orderEmb_sub_antitone e
      let μ := YoungDiagram.ofRowLensFin r hr_anti
      have hμ : μ ≤ rectangle i j := by
        rw [le_rectangle_iff]
        refine ⟨YoungDiagram.colLen_zero_ofRowLensFin_le r hr_anti, ?_⟩
        rw [width_def]
        dsimp only [μ]
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le r hr_anti le_rfl).trans_le
            (Nat.zero_le j)
        · have h0 : (⟨0, hi⟩ : Fin i).1 = 0 := rfl
          rw [← h0, YoungDiagram.rowLen_ofRowLensFin r hr_anti ⟨0, hi⟩]
          dsimp only [r]
          have hrem := orderEmb_add_rem_lt e ⟨i - 1 - 0, by omega⟩
          omega
      refine ⟨μ, hμ, ?_⟩
      rw [rectSubfigureToSubset]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, rfl⟩
        have hw : μ.rowLen (i - 1 - (m : ℕ)) ≤ j :=
          (rowLen_le_width μ _).trans (le_rectangle_iff.mp hμ).2
        have hlen_m : μ.rowLen (i - 1 - (m : ℕ)) = r ⟨i - 1 - (m : ℕ), by omega⟩ :=
          YoungDiagram.rowLen_ofRowLensFin r hr_anti ⟨i - 1 - (m : ℕ), by omega⟩
        have hm_eta : (⟨i - 1 - (i - 1 - (m : ℕ)), by omega⟩ : Fin i) = m :=
          Fin.ext (by dsimp only; omega)
        have hge : (m : ℕ) ≤ (e m : ℕ) := orderEmb_ge_index e m
        have hval : ((⟨min (μ.rowLen (i - 1 - (m : ℕ))) j + (m : ℕ), by omega⟩ :
            Fin (i + j)) : ℕ) = (e m : ℕ) := by
          dsimp only
          rw [Nat.min_eq_left hw, hlen_m]
          dsimp only [r]
          rw [hm_eta]
          omega
        rw [Fin.ext hval]
        exact Finset.orderEmbOfFin_mem s hs m
      · intro hx
        have hx' : x ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hx
        obtain ⟨m, rfl⟩ := hx'
        have hw : μ.rowLen (i - 1 - (m : ℕ)) ≤ j :=
          (rowLen_le_width μ _).trans (le_rectangle_iff.mp hμ).2
        have hlen_m : μ.rowLen (i - 1 - (m : ℕ)) = r ⟨i - 1 - (m : ℕ), by omega⟩ :=
          YoungDiagram.rowLen_ofRowLensFin r hr_anti ⟨i - 1 - (m : ℕ), by omega⟩
        have hm_eta : (⟨i - 1 - (i - 1 - (m : ℕ)), by omega⟩ : Fin i) = m :=
          Fin.ext (by dsimp only; omega)
        have hge : (m : ℕ) ≤ (e m : ℕ) := orderEmb_ge_index e m
        refine ⟨m, Fin.ext ?_⟩
        dsimp only
        rw [Nat.min_eq_left hw, hlen_m]
        dsimp only [r]
        rw [hm_eta]
        omega
  calc
    (Set.Iic (rectangle i j)).ncard =
        (rectSubfigureToSubset i j '' Set.Iic (rectangle i j)).ncard :=
      (rectSubfigureToSubset_injOn i j).ncard_image.symm
    _ = (Finset.powersetCard i (Finset.univ : Finset (Fin (i + j))) :
          Set (Finset (Fin (i + j)))).ncard := by rw [himg]
    _ = (Finset.powersetCard i (Finset.univ : Finset (Fin (i + j)))).card :=
      Set.ncard_coe_finset _
    _ = Nat.choose (i + j) i := by simp
    _ = Nat.choose (i + j) j := Nat.choose_symm_add

/-! ### Height and Width Bounds Over $\{1, 2, \dots, \lfloor x \rfloor\}$ -/

/-- $\mathcal{F}(2^h)$ is the least Ferrers diagram of height $\ge h$, so
$2^{\mathrm{height}(\mathcal{F}(n))} \le n$ for every $n \in \mathbf{N}$. -/
theorem two_pow_height_le (n : ℕ+) : 2 ^ height (ferrers n) ≤ (n : ℕ) := by
  let h := height (ferrers n)
  have hrect : rectangle h 1 ≤ ferrers n := by
    rw [YoungDiagram.le_iff_forall_rowLen_le]
    intro r
    rw [rowLen_rectangle]
    split_ifs with hr
    · have hr' : r < (ferrers n).rowLens.length := by
        rw [YoungDiagram.length_rowLens, ← height_def]
        exact hr
      rw [← YoungDiagram.get_rowLens (h := hr')]
      exact (ferrers n).pos_of_mem_rowLens _ (List.getElem_mem hr')
    · exact Nat.zero_le _
  have hmono : ferrersInv (rectangle h 1) ≤ ferrersInv (ferrers n) := ferrersInv_mono hrect
  have hleft : ferrersInv (ferrers (⟨2 ^ h, pow_pos (by decide) h⟩ : ℕ+)) =
      (⟨2 ^ h, pow_pos (by decide) h⟩ : ℕ+) :=
    ferrersInv_ferrers _
  rw [← ferrers_two_pow h, hleft, ferrersInv_ferrers] at hmono
  exact hmono

/-- For every $x \ge 1$ and $n \in \mathbf{N}$ with $n \le \lfloor x \rfloor$, the height of
$\mathcal{F}(n)$ is at most $\lfloor \lg x \rfloor$. -/
theorem height_ferrers_le_natFloor_logb {x : ℝ} (hx : 1 ≤ x) {n : ℕ+} (hn : (n : ℕ) ≤ ⌊x⌋₊) :
    height (ferrers n) ≤ ⌊Real.logb 2 x⌋₊ := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hpow : ((2 ^ height (ferrers n) : ℕ) : ℝ) ≤ x :=
    (Nat.cast_le.mpr ((two_pow_height_le n).trans hn)).trans (Nat.floor_le hx0)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hpow
  have hlog : (height (ferrers n) : ℝ) ≤ Real.logb 2 x := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos (by norm_num) _) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
    exact h1
  exact Nat.le_floor hlog

/-- $\mathcal{F}(p_w)$ is the least Ferrers diagram of width $\ge w$, so
$p_{\mathrm{width}(\mathcal{F}(n))} \le n$ for every $n > 1$. -/
theorem nthPrime_width_le (n : ℕ+) (hn : n ≠ 1) :
    nthPrime ⟨width (ferrers n), Nat.pos_of_ne_zero fun hw ↦ hn <| by
      apply ferrersEquiv.injective
      rw [ferrersEquiv_apply, ferrersEquiv_apply, ferrers_one]
      exact (width_eq_zero_iff _).mp hw⟩ ≤ (n : ℕ) := by
  have hwpos : 0 < width (ferrers n) := Nat.pos_of_ne_zero fun hw ↦ hn <| by
    apply ferrersEquiv.injective
    rw [ferrersEquiv_apply, ferrersEquiv_apply, ferrers_one]
    exact (width_eq_zero_iff _).mp hw
  let w : ℕ+ := ⟨width (ferrers n), hwpos⟩
  have hrect : rectangle 1 w ≤ ferrers n := by
    rw [YoungDiagram.le_iff_forall_rowLen_le]
    intro r
    rw [rowLen_rectangle]
    split_ifs with hr
    · have hr0 : r = 0 := Nat.lt_one_iff.mp hr
      subst hr0
      exact le_rfl
    · exact Nat.zero_le _
  have hmono : ferrersInv (rectangle 1 w) ≤ ferrersInv (ferrers n) := ferrersInv_mono hrect
  have hleft : ferrersInv (ferrers (⟨nthPrime w, pos_nthPrime w⟩ : ℕ+)) =
      (⟨nthPrime w, pos_nthPrime w⟩ : ℕ+) :=
    ferrersInv_ferrers _
  rw [← ferrers_nthPrime w, hleft, ferrersInv_ferrers] at hmono
  exact hmono

/-- For every $x \ge 0$ and $n \in \mathbf{N}$ with $n \le \lfloor x \rfloor$, the width of
$\mathcal{F}(n)$ is at most $\pi(x)$. -/
theorem width_ferrers_le_primeCounting {x : ℝ} {n : ℕ+} (hn : (n : ℕ) ≤ ⌊x⌋₊) :
    width (ferrers n) ≤ Nat.primeCounting ⌊x⌋₊ := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · have hwpos : 0 < width (ferrers n) := Nat.pos_of_ne_zero fun hw ↦ hn1 <| by
      apply ferrersEquiv.injective
      rw [ferrersEquiv_apply, ferrersEquiv_apply, ferrers_one]
      exact (width_eq_zero_iff _).mp hw
    let w : ℕ+ := ⟨width (ferrers n), hwpos⟩
    have hle : nthPrime w ≤ ⌊x⌋₊ := (nthPrime_width_le n hn1).trans hn
    have hidx := primeIndex_le_primeCounting (prime_nthPrime w) hle
    simp only [primeIndex_nthPrime] at hidx
    exact hidx

/-- For every $x \ge 1$ and $n \in \mathbf{N}$ with $n \le \lfloor x \rfloor$, $\mathcal{F}(n)$
fits inside the $\lfloor \lg x \rfloor \times \pi(x)$ rectangular Ferrers diagram. -/
theorem ferrers_le_rectangle_of_le_floor {x : ℝ} (hx : 1 ≤ x) {n : ℕ+} (hn : (n : ℕ) ≤ ⌊x⌋₊) :
    ferrers n ≤ rectangle ⌊Real.logb 2 x⌋₊ (Nat.primeCounting ⌊x⌋₊) :=
  le_rectangle_iff.mpr ⟨height_ferrers_le_natFloor_logb hx hn, width_ferrers_le_primeCounting hn⟩

/-! ### Combinatorial Inequalities and Main Bound (Theorem 1) -/

/-- For every $x \ge 1$, $\lfloor x \rfloor \le \binom{\lfloor \lg x \rfloor + \pi(x)}{\pi(x)}$.
-/
theorem natFloor_le_choose_height_width {x : ℝ} (hx : 1 ≤ x) :
    ⌊x⌋₊ ≤ Nat.choose (⌊Real.logb 2 x⌋₊ + Nat.primeCounting ⌊x⌋₊) (Nat.primeCounting ⌊x⌋₊) := by
  let h := ⌊Real.logb 2 x⌋₊
  let w := Nat.primeCounting ⌊x⌋₊
  let M : Finset ℕ := Finset.Icc 1 ⌊x⌋₊
  let embed : ℕ → YoungDiagram := fun k ↦ if hk : 0 < k then ferrers ⟨k, hk⟩ else ⊥
  have hembed : ∀ {k : ℕ} (hk : 0 < k), embed k = ferrers ⟨k, hk⟩ := fun hk ↦ by
    simp [embed, hk]
  have hinj : Set.InjOn embed (M : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc, M] at ha hb
    rw [hembed ha.1, hembed hb.1] at hab
    exact congrArg (fun u : ℕ+ ↦ (u : ℕ)) (ferrersEquiv.injective hab)
  have hsub : embed '' (M : Set ℕ) ⊆ Set.Iic (rectangle h w) := by
    rintro _ ⟨k, hk, rfl⟩
    simp only [Finset.coe_Icc, Set.mem_Icc, M] at hk
    rw [hembed hk.1, Set.mem_Iic]
    exact ferrers_le_rectangle_of_le_floor hx hk.2
  have hcard : ⌊x⌋₊ = (embed '' (M : Set ℕ)).ncard := by
    rw [hinj.ncard_image, Set.ncard_coe_finset]
    simp [M]
  calc
    ⌊x⌋₊ = (embed '' (M : Set ℕ)).ncard := hcard
    _ ≤ (Set.Iic (rectangle h w)).ncard :=
      Set.ncard_le_ncard hsub (YoungDiagram.finite_Iic (rectangle h w))
    _ = Nat.choose (h + w) w := ncard_Iic_rectangle h w

/-- For all $h, w \in \mathbb{N}$, $\binom{h + w}{w} \le (h + 1)^w$. -/
theorem choose_le_add_one_pow (h w : ℕ) : Nat.choose (h + w) w ≤ (h + 1) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
      have hmul : (w + 1) * Nat.choose (h + (w + 1)) (w + 1) =
          (h + w + 1) * Nat.choose (h + w) w := by
        have hstep := Nat.add_one_mul_choose_eq (h + w) w
        simpa [Nat.add_assoc, Nat.mul_comm] using hstep.symm
      have hstep_le : (h + w + 1) * Nat.choose (h + w) w ≤
          ((w + 1) * (h + 1)) * (h + 1) ^ w := by
        have h1 : h + w + 1 ≤ (w + 1) * (h + 1) := by nlinarith
        exact Nat.mul_le_mul h1 ih
      have hprod : (w + 1) * Nat.choose (h + (w + 1)) (w + 1) ≤
          (w + 1) * (h + 1) ^ (w + 1) := by
        calc
          (w + 1) * Nat.choose (h + (w + 1)) (w + 1) =
              (h + w + 1) * Nat.choose (h + w) w := hmul
          _ ≤ ((w + 1) * (h + 1)) * (h + 1) ^ w := hstep_le
          _ = (w + 1) * (h + 1) ^ (w + 1) := by ring
      exact Nat.le_of_mul_le_mul_left hprod (Nat.succ_pos w)

/-- For every $x \ge 1$, $2^{\lfloor \lg x \rfloor} \le (\lfloor \lg x \rfloor + 1)^{\pi(x)}$. -/
theorem two_pow_natFloor_logb_le_add_one_pow {x : ℝ} (hx : 1 ≤ x) :
    2 ^ ⌊Real.logb 2 x⌋₊ ≤ (⌊Real.logb 2 x⌋₊ + 1) ^ Nat.primeCounting ⌊x⌋₊ := by
  have hlog0 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (b := 2) (by norm_num) hx
  have hpow : ((2 ^ ⌊Real.logb 2 x⌋₊ : ℕ) : ℝ) ≤ x := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc
      (2 : ℝ) ^ ⌊Real.logb 2 x⌋₊ = (2 : ℝ) ^ (⌊Real.logb 2 x⌋₊ : ℝ) :=
        (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 x :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hlog0)
      _ = x := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (zero_lt_one.trans_le hx)
  have h2_le_floor : 2 ^ ⌊Real.logb 2 x⌋₊ ≤ ⌊x⌋₊ := Nat.le_floor hpow
  exact h2_le_floor.trans ((natFloor_le_choose_height_width hx).trans (choose_le_add_one_pow _ _))

/-- Theorem 1 (Eq. (2)): for every positive real number $x$,
$$\pi(x) \ge \frac{\lfloor \lg x \rfloor}{\lg(\lfloor \lg x \rfloor + 1)}.$$ -/
theorem primeCounting_ge_div_logb {x : ℝ} (hx : 0 < x) :
    (⌊Real.logb 2 x⌋ : ℝ) / Real.logb 2 ((⌊Real.logb 2 x⌋ : ℝ) + 1) ≤
      (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  by_cases hx2 : 2 ≤ x
  · have hlog1 : 1 ≤ Real.logb 2 x := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hx2
    have hlog0 : 0 ≤ Real.logb 2 x := zero_le_one.trans hlog1
    let h : ℕ := ⌊Real.logb 2 x⌋₊
    let w : ℕ := Nat.primeCounting ⌊x⌋₊
    have hh_cast : (⌊Real.logb 2 x⌋ : ℝ) = (h : ℝ) := by
      exact_mod_cast (Int.natCast_floor_eq_floor hlog0).symm
    have hh_pos : 1 ≤ h := Nat.le_floor (by exact_mod_cast hlog1 : ((1 : ℕ) : ℝ) ≤ Real.logb 2 x)
    have hpow_nat : 2 ^ h ≤ (h + 1) ^ w :=
      two_pow_natFloor_logb_le_add_one_pow (one_le_two.trans hx2)
    have hpow_real : ((2 : ℝ) ^ h) ≤ ((h : ℝ) + 1) ^ w := by
      exact_mod_cast hpow_nat
    have hlog_ineq : (h : ℝ) ≤ (w : ℝ) * Real.logb 2 ((h : ℝ) + 1) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos (by norm_num) _) hpow_real
      rw [Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
      exact h1
    have hden_pos : 0 < Real.logb 2 ((h : ℝ) + 1) := by
      refine Real.logb_pos (by norm_num : (1 : ℝ) < 2) ?_
      have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_pos
      linarith
    rw [hh_cast]
    exact (div_le_iff₀ hden_pos).mpr hlog_ineq
  · push Not at hx2
    by_cases hx1 : 1 ≤ x
    · have hlog_nonneg : 0 ≤ Real.logb 2 x := Real.logb_nonneg (b := 2) (by norm_num) hx1
      have hlog_lt_one : Real.logb 2 x < 1 := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_lt_logb (by norm_num) hx hx2
      have hfloor0 : ⌊Real.logb 2 x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hlog_nonneg, hlog_lt_one⟩
      simp [hfloor0]
    · push Not at hx1
      have hlog_neg : Real.logb 2 x < 0 := Real.logb_neg (by norm_num : (1 : ℝ) < 2) hx hx1
      have hfloor_lt0 : ⌊Real.logb 2 x⌋ < 0 := Int.floor_lt.mpr (by simpa using hlog_neg)
      have hfloor_le : ⌊Real.logb 2 x⌋ ≤ -1 := by omega
      have hnonpos : (⌊Real.logb 2 x⌋ : ℝ) / Real.logb 2 ((⌊Real.logb 2 x⌋ : ℝ) + 1) ≤ 0 := by
        rcases eq_or_lt_of_le hfloor_le with h1 | h2
        · simp [h1]
        · have hle2 : ⌊Real.logb 2 x⌋ ≤ -2 := by omega
          rcases eq_or_lt_of_le hle2 with h2' | h3
          · norm_num [h2']
          · have hnum_neg : (⌊Real.logb 2 x⌋ : ℝ) < 0 := by
              have : ⌊Real.logb 2 x⌋ < 0 := by omega
              exact_mod_cast this
            have harg_lt : (⌊Real.logb 2 x⌋ : ℝ) + 1 < -1 := by
              have : ⌊Real.logb 2 x⌋ ≤ -3 := by omega
              have : (⌊Real.logb 2 x⌋ : ℝ) ≤ -3 := by exact_mod_cast this
              linarith
            have hden_pos : 0 < Real.logb 2 ((⌊Real.logb 2 x⌋ : ℝ) + 1) := by
              rw [← Real.logb_neg_eq_logb]
              exact Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith)
            exact div_nonpos_of_nonpos_of_nonneg hnum_neg.le hden_pos.le
      exact hnonpos.trans (Nat.cast_nonneg _)

/-! ### Unboundedness of the Lower Bound and Infinitude of Primes -/

/-- As $x \to \infty$, the lower bound $\lfloor \lg x \rfloor / \lg(\lfloor \lg x \rfloor + 1)$
diverges to $+\infty$. -/
theorem tendsto_ferrers_primeCounting_bound :
    Filter.Tendsto
      (fun x : ℝ ↦ (⌊Real.logb 2 x⌋ : ℝ) / Real.logb 2 ((⌊Real.logb 2 x⌋ : ℝ) + 1))
      Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x) Filter.atTop Filter.atTop :=
    Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)
  have hfloor_id : Filter.Tendsto (fun y : ℝ ↦ (⌊y⌋ : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun y ↦ (Int.sub_one_lt_floor y).le) ?_
    exact Filter.tendsto_atTop_add_const_right Filter.atTop (-1) Filter.tendsto_id
  have hfloor : Filter.Tendsto (fun x : ℝ ↦ (⌊Real.logb 2 x⌋ : ℝ)) Filter.atTop Filter.atTop :=
    hfloor_id.comp hlog
  suffices h : Filter.Tendsto (fun u : ℝ ↦ u / Real.logb 2 (u + 1)) Filter.atTop Filter.atTop from
    h.comp hfloor
  have hinv_tendsto :
      Filter.Tendsto (fun u : ℝ ↦ Real.logb 2 (u + 1) / u) Filter.atTop (nhds 0) := by
    have hlog_div :
        Filter.Tendsto (fun t : ℝ ↦ Real.log t / t) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hshift :
        Filter.Tendsto (fun u : ℝ ↦ (Real.log (u + 1) / (u + 1)) * ((u + 1) / u) / Real.log 2)
          Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun u : ℝ ↦ Real.log (u + 1) / (u + 1)) Filter.atTop (nhds 0) :=
        hlog_div.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id)
      have h2 : Filter.Tendsto (fun u : ℝ ↦ (u + 1) / u) Filter.atTop (nhds 1) := by
        have h_one_div : Filter.Tendsto (fun u : ℝ ↦ (1 : ℝ) / u) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop Filter.tendsto_id
        have h_add := tendsto_const_nhds (x := (1 : ℝ)).add h_one_div
        rw [add_zero] at h_add
        refine h_add.congr' ?_
        filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with u hu
        field_simp [hu]
      have hmul := (h1.mul h2).div_const (Real.log 2)
      simpa using hmul
    refine hshift.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    have hu' : u ≠ 0 := ne_of_gt hu
    have hu1 : u + 1 ≠ 0 := by linarith
    rw [Real.logb]
    field_simp [hu', hu1]
  have hpos_ev : ∀ᶠ u : ℝ in Filter.atTop, 0 < Real.logb 2 (u + 1) / u := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with u hu
    have hnum : 0 < Real.logb 2 (u + 1) := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith)
    exact div_pos hnum (zero_lt_one.trans hu)
  have hinv_top :
      Filter.Tendsto (fun u : ℝ ↦ (Real.logb 2 (u + 1) / u)⁻¹) Filter.atTop Filter.atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv_tendsto hpos_ev)
  refine hinv_top.congr fun u ↦ ?_
  rw [inv_div]

/-- As $x \to \infty$, the prime counting function $\pi(x)$ diverges to $+\infty$. -/
theorem tendsto_primeCounting_floor_atTop :
    Filter.Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ tendsto_ferrers_primeCounting_bound
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  exact primeCounting_ge_div_logb hx

/-- Corollary (Abstract & Section 1): there are infinitely many prime numbers. -/
theorem infinite_primes : {p : ℕ | p.Prime}.Infinite := by
  intro hfin
  let P : Finset ℕ := hfin.toFinset
  have hbound : ∀ x : ℝ, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (P.card : ℝ) := by
    intro x
    have hcard : Nat.primeCounting ⌊x⌋₊ ≤ P.card := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      refine Finset.card_le_card fun p hp ↦ ?_
      rw [Nat.mem_primesLE] at hp
      exact hfin.mem_toFinset.mpr hp.2
    exact Nat.cast_le.mpr hcard
  have hev := (Filter.tendsto_atTop.mp tendsto_primeCounting_floor_atTop) ((P.card : ℝ) + 1)
  obtain ⟨x, hx⟩ := hev.exists
  linarith [hbound x]

end Papers.arxiv_2311_03322
