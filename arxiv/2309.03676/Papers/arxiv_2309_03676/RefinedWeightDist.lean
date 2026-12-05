module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anina Gruica, Benjamin Jany, and Alberto Ravagnani, "LRCs: Duality, LP Bounds, and Field Size",
arXiv:2309.03676 (v1), https://arxiv.org/abs/2309.03676. Original paper copyright (c) 2023 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.InformationTheory.LocallyRepairableCode.DualCheckLocality
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import TauCeti.InformationTheory.Coding.Duality

/-!
# Refined Weight Distribution and Shortened Subcodes for Linear Codes

This module formalizes Sections 3.1–3.5 of Section 3 of Gruica, Jany,
and Ravagnani, *LRCs: Duality, LP Bounds, and Field Size* (`arXiv:2309.03676v1`). For a linear
code $\mathcal{C} \le \mathbb{F}_q^n$ and coordinate subset $S \subseteq [n]$, we introduce the
refined weight distribution
$$W_i^S(\mathcal{C}) := |\{x \in \mathcal{C} : w_{\mathrm{H}}(x) = i,\ S \subseteq \sigma(x)\}|,$$
the shortened subcode $\mathcal{C}(T) = \{x \in \mathcal{C} : \sigma(x) \subseteq T\}$, and the
support-sandwiched subset $\mathcal{C}(S, T) = \{x \in \mathcal{C} : S \subseteq \sigma(x)
\subseteq T\}$. We prove the dual-support characterization of locality, the superset
double-counting identity relating $W_i^A(\mathcal{C})$ to
$\sum_{A \subseteq S,\, |S| = t} W_i^S(\mathcal{C})$, and the inclusion-exclusion duality formula
for $|\mathcal{C}(S, T)|$.

## Main declarations

* `Papers.arxiv_2309_03676.hasLocality_iff_exists_dual_support`: Lemma 3.1,
  characterizing locality $r$ of a linear code via dual codewords of weight at most $r + 1$
  covering each coordinate.
* `Papers.arxiv_2309_03676.refinedWeightFinset`, `Papers.arxiv_2309_03676.refinedWeightDist`:
  Definition 3.2, the finite set of weight-$i$ codewords whose support contains
  $S$ and its cardinality $W_i^S(\mathcal{C})$.
* `Papers.arxiv_2309_03676.choose_mul_refinedWeightDist_eq_sum`,
  `Papers.arxiv_2309_03676.refinedWeightDist_eq_inv_choose_mul_sum`: Lemma 3.3, expressing
  $W_i^A(\mathcal{C})$ via $W_i^S(\mathcal{C})$ over $t$-element supersets $S \supseteq A$.
* `Papers.arxiv_2309_03676.shortenedSubcode`, `Papers.arxiv_2309_03676.supportBoundedSet`:
  Definition 3.4, the shortened subcode $\mathcal{C}(T)$ inside the ambient
  word space and the finite set $\mathcal{C}(S, T)$.
* `Papers.arxiv_2309_03676.card_shortenedSubcode_eq_dual`,
  `Papers.arxiv_2309_03676.card_supportBoundedSet_eq_sum_shortenedSubcode`,
  `Papers.arxiv_2309_03676.card_supportBoundedSet_eq`: Proposition 3.5,
  expressing $|\mathcal{C}(S, T)|$ via shortened subcodes of the Euclidean dual $\mathcal{C}^\perp$.

## Source correspondence

* `GJR.tex`, Section 3 (`\label{sec:finerweight}`, lines 423–508):
  * Lemma 3.1 (`\label{local/sup}`, lines 433–435): `hasLocality_iff_exists_dual_support`.
  * Definition 3.2 (`\label{def:wis}`, lines 441–448): `refinedWeightFinset`, `refinedWeightDist`,
    `refinedWeightDist_empty_eq_weightDistribution`.
  * Lemma 3.3 (`\label{lem:countS}`, lines 452–468): `choose_mul_refinedWeightDist_eq_sum`,
    `refinedWeightDist_eq_inv_choose_mul_sum`.
  * Definition 3.4 (`\label{def:cst}`, lines 472–480): `shortenedSubcode`, `supportBoundedSet`.
  * Proposition 3.5 (`\label{prop:cst}`, lines 485–508): `card_shortenedSubcode_eq_dual`,
    `card_supportBoundedSet_eq_sum_shortenedSubcode`, `card_supportBoundedSet_eq`.
-/

public section

open TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

namespace Papers.arxiv_2309_03676

/-! ### 1. Dual-Support Characterization of Locality (Lemma 3.1) -/

section DualSupportLocality

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- **Lemma 3.1**: a linear code $\mathcal{C} \le \mathbb{F}_q^n$ has
locality $r$ if and only if for every coordinate $i \in [n]$ there exists a dual codeword
$x \in \mathcal{C}^\perp$ with $i \in \sigma(x)$ and $w_{\mathrm{H}}(x) \le r + 1$. -/
theorem hasLocality_iff_exists_dual_support {C : LinearCode F ι} {r : ℕ} :
    HasLocality (C : Set (ι → F)) r ↔
      ∀ i : ι, ∃ x ∈ Submodule.euclideanDual C, i ∈ wordSupport x ∧ hammingNorm x ≤ r + 1 := by
  rw [← C.hasBoundedLocality_iff_hasLocality, hasBoundedLocality_iff]
  refine forall_congr' fun i ↦ exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
  rw [mem_wordSupport, and_comm]

end DualSupportLocality

/-! ### 2. Refined Weight Distribution and Superset Double Counting (Definition 3.2, Lemma 3.3) -/

section RefinedWeightDist

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq F]

/-- **Definition 3.2**: the finite set
$\{x \in \mathcal{C} : w_{\mathrm{H}}(x) = i,\ S \subseteq \sigma(x)\}$ of codewords in
$\mathcal{C}$ of Hamming weight $i$ containing $S$ in their support. -/
noncomputable def refinedWeightFinset (C : LinearCode F ι) (S : Finset ι) (i : ℕ) :
    Finset (ι → F) :=
  (Set.toFinite {x : ι → F | x ∈ C ∧ hammingNorm x = i ∧ S ⊆ wordSupport x}).toFinset

/-- Definitional expansion of `refinedWeightFinset`. -/
theorem refinedWeightFinset_def (C : LinearCode F ι) (S : Finset ι) (i : ℕ) :
    refinedWeightFinset C S i =
      (Set.toFinite {x : ι → F | x ∈ C ∧ hammingNorm x = i ∧ S ⊆ wordSupport x}).toFinset := by
  rfl

/-- Membership characterization for `refinedWeightFinset`. -/
@[simp, grind =]
theorem mem_refinedWeightFinset {C : LinearCode F ι} {S : Finset ι} {i : ℕ} {x : ι → F} :
    x ∈ refinedWeightFinset C S i ↔ x ∈ C ∧ hammingNorm x = i ∧ S ⊆ wordSupport x := by
  simp [refinedWeightFinset]

/-- **Definition 3.2**: the refined weight distribution
$W_i^S(\mathcal{C}) = |\{x \in \mathcal{C} : w_{\mathrm{H}}(x) = i,\ S \subseteq \sigma(x)\}|$. -/
noncomputable def refinedWeightDist (C : LinearCode F ι) (S : Finset ι) (i : ℕ) : ℕ :=
  (refinedWeightFinset C S i).card

/-- Definitional expansion of `refinedWeightDist`. -/
theorem refinedWeightDist_def (C : LinearCode F ι) (S : Finset ι) (i : ℕ) :
    refinedWeightDist C S i = (refinedWeightFinset C S i).card := by
  rfl

/-- For $S = \emptyset$, the refined weight distribution $W_i^\emptyset(\mathcal{C})$ recovers the
classical weight distribution $W_i(\mathcal{C})$. -/
@[simp]
theorem refinedWeightDist_empty_eq_weightDistribution (C : LinearCode F ι) (i : ℕ) :
    refinedWeightDist C ∅ i = (C : Set (ι → F)).weightDistribution i := by
  rw [refinedWeightDist_def, (C : Set (ι → F)).weightDistribution_eq_card_filter (Set.toFinite _)]
  congr 1; ext x; simp

/-- At weight $0$ and $S = \emptyset$, $W_0^\emptyset(\mathcal{C}) = 1$. -/
theorem refinedWeightDist_zero_empty (C : LinearCode F ι) :
    refinedWeightDist C ∅ 0 = 1 := by
  rw [refinedWeightDist_empty_eq_weightDistribution, Set.weightDistribution_zero C.zero_mem]

/-- Whenever $i < |S|$, $W_i^S(\mathcal{C}) = 0$. -/
@[simp]
theorem refinedWeightDist_eq_zero_of_lt_card (C : LinearCode F ι) {S : Finset ι} {i : ℕ}
    (hi : i < S.card) :
    refinedWeightDist C S i = 0 := by
  rw [refinedWeightDist_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨_, hwt, hsub⟩ := mem_refinedWeightFinset.mp hx
  have hle : S.card ≤ i := by rw [← hwt, ← card_wordSupport]; exact Finset.card_le_card hsub
  omega

/-- At weight $0$ and $S \ne \emptyset$, $W_0^S(\mathcal{C}) = 0$. -/
theorem refinedWeightDist_zero_of_nonempty (C : LinearCode F ι) {S : Finset ι} (hS : S.Nonempty) :
    refinedWeightDist C S 0 = 0 :=
  refinedWeightDist_eq_zero_of_lt_card C hS.card_pos

/-- Whenever $i > n$, $W_i^S(\mathcal{C}) = 0$. -/
@[simp]
theorem refinedWeightDist_eq_zero_of_card_lt (C : LinearCode F ι) (S : Finset ι) {i : ℕ}
    (hi : Fintype.card ι < i) :
    refinedWeightDist C S i = 0 := by
  rw [refinedWeightDist_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨_, hwt, _⟩ := mem_refinedWeightFinset.mp hx
  have hle : i ≤ Fintype.card ι := hwt ▸ hammingNorm_le_card_fintype
  omega

/-- For $1 \le i < d(\mathcal{C})$, there are no nonzero codewords of weight $i$, so
$W_i^S(\mathcal{C}) = 0$. -/
theorem refinedWeightDist_eq_zero_of_lt_hammingMinDist (C : LinearCode F ι) (S : Finset ι)
    {i : ℕ} (hi0 : 1 ≤ i) (hilt : i < (C : Set (ι → F)).hammingMinDist) :
    refinedWeightDist C S i = 0 := by
  rw [refinedWeightDist_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hxC, hwt, _⟩ := mem_refinedWeightFinset.mp hx
  have hx0 : x ≠ 0 := by rintro rfl; rw [hammingNorm_zero] at hwt; omega
  have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hxC hx0
  omega

/-- When $|S| = i$, a codeword of weight $i$ contains $S$ in its support if and only if its support
equals $S$: $W_i^S(\mathcal{C}) = |\{x \in \mathcal{C} : \sigma(x) = S\}|$. -/
theorem refinedWeightDist_eq_card_support_eq_of_card_eq (C : LinearCode F ι) {S : Finset ι}
    {i : ℕ} (hS : S.card = i) :
    refinedWeightDist C S i =
      (Set.toFinite {x : ι → F | x ∈ C ∧ wordSupport x = S}).toFinset.card := by
  rw [refinedWeightDist_def]
  congr 1; ext x
  simp only [mem_refinedWeightFinset, Set.Finite.mem_toFinset, Set.mem_ofPred]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hwt, hsub⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_wordSupport, hwt, hS])).symm
  · rw [← card_wordSupport, hEq, hS]; exact ⟨rfl, Finset.Subset.rfl⟩

/-- Helper counting subsets $S$ of cardinality $t$ sandwiched between $A$ and $U$ ($A \subseteq U$):
$|\{S \in \binom{\iota}{t} : A \subseteq S \subseteq U\}| = \binom{|U| - |A|}{t - |A|}$. -/
theorem card_powersetCard_filter_subset [DecidableEq ι] {A U : Finset ι} {t : ℕ}
    (hAU : A ⊆ U) (hAt : A.card ≤ t) :
    ({S ∈ (Finset.univ : Finset ι).powersetCard t | A ⊆ S ∧ S ⊆ U}).card =
      (U.card - A.card).choose (t - A.card) := by
  rw [← Finset.card_sdiff_of_subset hAU, ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun S _ ↦ S \ A) (fun B _ ↦ B ∪ A) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    exact ⟨Finset.sdiff_subset_sdiff hS.2.2 Finset.Subset.rfl,
      Finset.card_sdiff_of_subset hS.2.1 ▸ hS.1 ▸ rfl⟩
  · intro B hB
    simp only [Finset.mem_powersetCard, Finset.subset_sdiff] at hB
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [Finset.card_union_of_disjoint hB.1.2, hB.2, Nat.sub_add_cancel hAt]
    exact ⟨rfl, Finset.subset_union_right, Finset.union_subset hB.1.1 hAU⟩
  · intro S hS; exact Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS).2.1
  · intro B hB
    exact Finset.union_sdiff_cancel_right
      (Finset.subset_sdiff.mp (Finset.mem_powersetCard.mp hB).1).2

variable [DecidableEq ι]

/-- **Lemma 3.3 (`\label{lem:countS}`, multiplicative form)**: for any linear code
$\mathcal{C} \le \mathbb{F}_q^n$, $A \subseteq [n]$, and $|A| \le t$,
$$\binom{i - |A|}{t - |A|} W_i^A(\mathcal{C}) =
  \sum_{\substack{A \subseteq S \subseteq [n] \\ |S| = t}} W_i^S(\mathcal{C}).$$ -/
theorem choose_mul_refinedWeightDist_eq_sum (C : LinearCode F ι) (A : Finset ι) (i t : ℕ)
    (hAt : A.card ≤ t) :
    (i - A.card).choose (t - A.card) * refinedWeightDist C A i =
      ∑ S ∈ Finset.univ.powersetCard t with A ⊆ S, refinedWeightDist C S i := by
  classical
  have hS : ∀ S ∈ (Finset.univ.powersetCard t).filter (fun S ↦ A ⊆ S),
      refinedWeightDist C S i =
        ∑ x ∈ refinedWeightFinset C A i, if S ⊆ wordSupport x then 1 else 0 := by
    intro S hS
    have hAS : A ⊆ S := (Finset.mem_filter.mp hS).2
    rw [refinedWeightDist_def, Finset.sum_boole, Nat.cast_id]
    congr 1; ext x
    simp only [Finset.mem_filter, mem_refinedWeightFinset]
    exact ⟨fun ⟨hxC, hwt, hSx⟩ ↦ ⟨⟨hxC, hwt, hAS.trans hSx⟩, hSx⟩,
      fun ⟨⟨hxC, hwt, _⟩, hSx⟩ ↦ ⟨hxC, hwt, hSx⟩⟩
  rw [Finset.sum_congr rfl hS, Finset.sum_comm]
  have hx : ∀ x ∈ refinedWeightFinset C A i,
      (∑ S ∈ Finset.univ.powersetCard t with A ⊆ S, if S ⊆ wordSupport x then 1 else 0) =
        (i - A.card).choose (t - A.card) := by
    intro x hx
    obtain ⟨_, hwt, hAx⟩ := mem_refinedWeightFinset.mp hx
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_filter,
      card_powersetCard_filter_subset hAx hAt, card_wordSupport, hwt]
  rw [Finset.sum_congr rfl hx, Finset.sum_const, smul_eq_mul, mul_comm, refinedWeightDist_def]

/-- **Lemma 3.3**: for any linear code $\mathcal{C} \le \mathbb{F}_q^n$,
$A \subseteq [n]$, and $|A| \le t \le i$,
$$W_i^A(\mathcal{C}) = \binom{i - |A|}{t - |A|}^{-1}
  \sum_{\substack{A \subseteq S \subseteq [n] \\ |S| = t}} W_i^S(\mathcal{C}).$$ -/
theorem refinedWeightDist_eq_inv_choose_mul_sum (C : LinearCode F ι) (A : Finset ι) {i t : ℕ}
    (hAt : A.card ≤ t) (hti : t ≤ i) :
    (refinedWeightDist C A i : ℝ) =
      ((i - A.card).choose (t - A.card) : ℝ)⁻¹ *
        ∑ S ∈ Finset.univ.powersetCard t with A ⊆ S, (refinedWeightDist C S i : ℝ) := by
  have hpos : 0 < (i - A.card).choose (t - A.card) :=
    Nat.choose_pos (Nat.sub_le_sub_right hti A.card)
  have hne : ((i - A.card).choose (t - A.card) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hmul : ((i - A.card).choose (t - A.card) : ℝ) * (refinedWeightDist C A i : ℝ) =
      ∑ S ∈ Finset.univ.powersetCard t with A ⊆ S, (refinedWeightDist C S i : ℝ) := by
    exact_mod_cast choose_mul_refinedWeightDist_eq_sum C A i t hAt
  rw [← hmul, inv_mul_cancel_left₀ hne]

end RefinedWeightDist

/-! ### 3. Shortened Subcodes and Support-Sandwiched Sets (Definition 3.4, Proposition 3.5) -/

section PowersetSums

variable {ι : Type*}

/-- Polynomial identity $\sum_{E \subseteq U} x^{|E|} = (1 + x)^{|U|}$ over the powerset of a
finite set `U`. -/
theorem sum_powerset_pow (U : Finset ι) (x : ℝ) :
    ∑ E ∈ U.powerset, x ^ E.card = (1 + x) ^ U.card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a U ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hmul : ∑ E ∈ U.powerset, x ^ (insert a E).card =
        x * ∑ E ∈ U.powerset, x ^ E.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun E hE ↦ ?_
      rw [Finset.card_insert_of_notMem (fun haE ↦ ha (Finset.mem_powerset.mp hE haE)), pow_succ']
    rw [hmul, ih]; ring

/-- Alternating powerset sum $\sum_{A \subseteq B} (-1)^{|A|} = [B = \emptyset]$. -/
theorem sum_powerset_neg_one_pow [DecidableEq ι] (B : Finset ι) :
    ∑ A ∈ B.powerset, (-1 : ℝ) ^ A.card = if B = ∅ then 1 else 0 := by
  rw [sum_powerset_pow B (-1 : ℝ)]
  by_cases hB : B = ∅
  · subst hB; simp
  · have hne : B.card ≠ 0 := (Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hB)).ne'
    simp [hB, zero_pow hne]

end PowersetSums

section ShortenedAndSupportBounded

variable {F ι : Type*} [Field F]

/-- **Definition 3.4**: the shortened subcode
$\mathcal{C}(T) = \{x \in \mathcal{C} : \sigma(x) \subseteq T\}$ inside the ambient word space
$\iota \to F$. -/
def shortenedSubcode (C : LinearCode F ι) (T : Finset ι) : LinearCode F ι :=
  C ⊓ Submodule.pi (T : Set ι)ᶜ fun _ ↦ (⊥ : Submodule F F)

/-- Definitional expansion of `shortenedSubcode`. -/
theorem shortenedSubcode_def (C : LinearCode F ι) (T : Finset ι) :
    shortenedSubcode C T = C ⊓ Submodule.pi (T : Set ι)ᶜ fun _ ↦ (⊥ : Submodule F F) := by
  rfl

/-- The dimension of `shortenedSubcode C T` equals the dimension of the shortened code
`shorten C T`. -/
theorem finrank_shortenedSubcode_eq_shorten (C : LinearCode F ι) (T : Finset ι) :
    Module.finrank F (shortenedSubcode C T) = Module.finrank F (shorten C (T : Set ι)) :=
  (finrank_shorten_eq C (T : Set ι)).symm

/-- Over a finite field $F$, $|\mathcal{C}(T)| = |F|^{\dim \mathrm{shorten}(\mathcal{C}, T)}$. -/
theorem card_shortenedSubcode [Finite ι] [Fintype F] (C : LinearCode F ι) (T : Finset ι) :
    Nat.card (shortenedSubcode C T) =
      Fintype.card F ^ Module.finrank F (shorten C (T : Set ι)) := by
  rw [← finrank_shortenedSubcode_eq_shorten, ← Nat.card_eq_fintype_card (α := F),
    Module.natCard_eq_pow_finrank (K := F)]

variable [Fintype ι]

/-- Dimension duality for `shortenedSubcode`:
$\dim \mathcal{C}(U) + (n - |U|) = \dim \mathcal{C} + \dim \mathcal{C}^\perp(U^c)$. -/
theorem finrank_shortenedSubcode_add_card_sub_eq [DecidableEq ι] (C : LinearCode F ι)
    (U : Finset ι) :
    Module.finrank F (shortenedSubcode C U) + (Fintype.card ι - U.card) =
      Module.finrank F C +
        Module.finrank F (shortenedSubcode (Submodule.euclideanDual C) Uᶜ) := by
  have h1 := finrank_shorten_add_finrank_puncture_compl C (U : Set ι)
  have h2 := Submodule.finrank_add_finrank_euclideanDual (puncture C (U : Set ι)ᶜ)
  rw [euclideanDual_puncture] at h2
  have hcard : Fintype.card ↥(U : Set ι)ᶜ = Fintype.card ι - U.card := by
    rw [← Nat.card_eq_fintype_card, ← Finset.coe_compl, Nat.card_coe_set_eq,
      Set.ncard_coe_finset, Finset.card_compl]
  have hshort : Module.finrank F (shortenedSubcode (Submodule.euclideanDual C) Uᶜ) =
      Module.finrank F (shorten (Submodule.euclideanDual C) (U : Set ι)ᶜ) := by
    rw [finrank_shortenedSubcode_eq_shorten, Finset.coe_compl]
  rw [hcard] at h2
  rw [finrank_shortenedSubcode_eq_shorten, hshort]
  omega

/-- Duality cardinality identity for shortened subcodes (Proposition 3.5 proof, line 505):
$$|\mathcal{C}(U)| = \frac{|\mathcal{C}| \cdot |\mathcal{C}^\perp(U^c)|}{q^{n - |U|}}.$$ -/
theorem card_shortenedSubcode_eq_dual [Fintype F] [DecidableEq ι] (C : LinearCode F ι)
    (U : Finset ι) :
    (Nat.card (shortenedSubcode C U) : ℝ) =
      (Nat.card C : ℝ) *
        (Nat.card (shortenedSubcode (Submodule.euclideanDual C) Uᶜ) : ℝ) /
        (Fintype.card F : ℝ) ^ (Fintype.card ι - U.card) := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow_ne : (Fintype.card F : ℝ) ^ (Fintype.card ι - U.card) ≠ 0 := pow_ne_zero _ hq
  rw [eq_div_iff hpow_ne]
  have hcard : ∀ D : LinearCode F ι,
      (Nat.card D : ℝ) = (Fintype.card F : ℝ) ^ Module.finrank F D := by
    intro D
    have hD : Nat.card D = Fintype.card F ^ Module.finrank F D := by
      rw [← Nat.card_eq_fintype_card (α := F), Module.natCard_eq_pow_finrank (K := F)]
    exact_mod_cast hD
  rw [hcard (shortenedSubcode C U), hcard C,
    hcard (shortenedSubcode (Submodule.euclideanDual C) Uᶜ), ← pow_add, ← pow_add,
    finrank_shortenedSubcode_add_card_sub_eq C U]

variable [DecidableEq F]

/-- Membership characterization for `shortenedSubcode`: $x \in \mathcal{C}(T)$ if and only if
$x \in \mathcal{C}$ and $\sigma(x) \subseteq T$. -/
@[simp, grind =]
theorem mem_shortenedSubcode {C : LinearCode F ι} {T : Finset ι} {x : ι → F} :
    x ∈ shortenedSubcode C T ↔ x ∈ C ∧ wordSupport x ⊆ T := by
  simp only [shortenedSubcode, Submodule.mem_inf, Submodule.mem_pi, Set.mem_compl_iff,
    Finset.mem_coe, Submodule.mem_bot, Finset.subset_iff, mem_wordSupport]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · by_contra hiT; exact hi (h i hiT)
  · by_contra hxi; exact hi (h hxi)

variable [Fintype F]

/-- **Definition 3.4**: the finite set
$\mathcal{C}(S, T) = \{x \in \mathcal{C} : S \subseteq \sigma(x) \subseteq T\}$. -/
noncomputable def supportBoundedSet (C : LinearCode F ι) (S T : Finset ι) : Finset (ι → F) :=
  (Set.toFinite {x : ι → F | x ∈ C ∧ S ⊆ wordSupport x ∧ wordSupport x ⊆ T}).toFinset

/-- Definitional expansion of `supportBoundedSet`. -/
theorem supportBoundedSet_def (C : LinearCode F ι) (S T : Finset ι) :
    supportBoundedSet C S T =
      (Set.toFinite {x : ι → F | x ∈ C ∧ S ⊆ wordSupport x ∧ wordSupport x ⊆ T}).toFinset := by
  rfl

/-- Membership characterization for `supportBoundedSet`. -/
@[simp, grind =]
theorem mem_supportBoundedSet {C : LinearCode F ι} {S T : Finset ι} {x : ι → F} :
    x ∈ supportBoundedSet C S T ↔ x ∈ C ∧ S ⊆ wordSupport x ∧ wordSupport x ⊆ T := by
  simp [supportBoundedSet]

/-- When $S = \emptyset$, $|\mathcal{C}(\emptyset, T)| = |\mathcal{C}(T)|$. -/
@[simp]
theorem supportBoundedSet_empty_left_card (C : LinearCode F ι) (T : Finset ι) :
    (supportBoundedSet C ∅ T).card = Nat.card (shortenedSubcode C T) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext x; simp

/-- Inclusion-exclusion identity for $|\mathcal{C}(S, T)|$ (Proposition 3.5 proof, line 500):
$$|\mathcal{C}(S, T)| = \sum_{A \subseteq S} (-1)^{|A|} |\mathcal{C}(T \setminus A)|.$$ -/
theorem card_supportBoundedSet_eq_sum_shortenedSubcode [DecidableEq ι] (C : LinearCode F ι)
    (S T : Finset ι) :
    ((supportBoundedSet C S T).card : ℝ) =
      ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * (Nat.card (shortenedSubcode C (T \ A)) : ℝ) := by
  have hterm : ∀ A ∈ S.powerset,
      (-1 : ℝ) ^ A.card * (Nat.card (shortenedSubcode C (T \ A)) : ℝ) =
        ∑ x ∈ supportBoundedSet C ∅ T,
          if A ⊆ S \ wordSupport x then (-1 : ℝ) ^ A.card else 0 := by
    intro A hA
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    rw [← supportBoundedSet_empty_left_card, ← Finset.sum_filter]
    have hfilt : (supportBoundedSet C ∅ T).filter (fun x ↦ A ⊆ S \ wordSupport x) =
        supportBoundedSet C ∅ (T \ A) := by
      ext x
      simp only [Finset.mem_filter, mem_supportBoundedSet, Finset.empty_subset, true_and,
        Finset.subset_sdiff]
      exact ⟨fun ⟨⟨hxC, hxT⟩, _, hdisj⟩ ↦ ⟨hxC, hxT, hdisj.symm⟩,
        fun ⟨hxC, hxT, hdisj⟩ ↦ ⟨⟨hxC, hxT⟩, hAS, hdisj.symm⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hx : ∀ x ∈ supportBoundedSet C ∅ T,
      (∑ A ∈ S.powerset, if A ⊆ S \ wordSupport x then (-1 : ℝ) ^ A.card else 0) =
        if S ⊆ wordSupport x then 1 else 0 := by
    intro x _
    rw [← Finset.sum_filter]
    have hpow : S.powerset.filter (fun A ↦ A ⊆ S \ wordSupport x) =
        (S \ wordSupport x).powerset := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans Finset.sdiff_subset, h⟩⟩
    rw [hpow, sum_powerset_neg_one_pow]
    simp only [Finset.sdiff_eq_empty_iff_subset]
  rw [Finset.sum_congr rfl hx, ← Finset.sum_filter]
  have hST : (supportBoundedSet C ∅ T).filter (fun x ↦ S ⊆ wordSupport x) =
      supportBoundedSet C S T := by
    ext x
    simp only [Finset.mem_filter, mem_supportBoundedSet, Finset.empty_subset, true_and]
    tauto
  rw [hST, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Proposition 3.5**: for any linear code $\mathcal{C} \le \mathbb{F}_q^n$
and $S \subseteq T \subseteq [n]$,
$$|\mathcal{C}(S, T)| = |\mathcal{C}| \sum_{A \subseteq S} (-1)^{|A|}
  \frac{|\mathcal{C}^\perp(T^c \cup A)|}{q^{n - |T| + |A|}}.$$ -/
theorem card_supportBoundedSet_eq [DecidableEq ι] (C : LinearCode F ι) {S T : Finset ι}
    (hST : S ⊆ T) :
    ((supportBoundedSet C S T).card : ℝ) =
      (Nat.card C : ℝ) *
        ∑ A ∈ S.powerset,
          (-1 : ℝ) ^ A.card *
            ((Nat.card (shortenedSubcode (Submodule.euclideanDual C) (Tᶜ ∪ A)) : ℝ) /
              (Fintype.card F : ℝ) ^ (Fintype.card ι - T.card + A.card)) := by
  rw [card_supportBoundedSet_eq_sum_shortenedSubcode C S T, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAT : A ⊆ T := (Finset.mem_powerset.mp hA).trans hST
  have hcompl : (T \ A)ᶜ = Tᶜ ∪ A := by ext i; by_cases hiT : i ∈ T <;> simp [hiT]
  have hcard : Fintype.card ι - (T \ A).card = Fintype.card ι - T.card + A.card := by
    have hTA : (T \ A).card = T.card - A.card := Finset.card_sdiff_of_subset hAT
    have hAT_card : A.card ≤ T.card := Finset.card_le_card hAT
    have hT_card : T.card ≤ Fintype.card ι := Finset.card_le_univ T
    omega
  rw [card_shortenedSubcode_eq_dual C (T \ A), hcompl, hcard]; ring

end ShortenedAndSupportBounded

end Papers.arxiv_2309_03676
