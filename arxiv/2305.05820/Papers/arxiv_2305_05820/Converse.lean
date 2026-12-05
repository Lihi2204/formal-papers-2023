module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kel Levick, Ilan Shomorony, "Fundamental
   Limits of Multiple Sequence Reconstruction from Substrings", arXiv:2305.05820 (v1),
   https://arxiv.org/abs/2305.05820v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Cantelli
public import Papers.arxiv_2305_05820.RepeatFree

/-!
# Section V — Paley–Zygmund Inequality and First Converse Regime ($\beta < 2\alpha + 1$)

Formalizes the first part of Section V (`\label{sec:converse}`, `main.tex` lines 713–782) and the
boundary splicing erratum of Section IV (`main.tex` lines 487–491) of Kel Levick and Ilan
Shomorony, *Fundamental Limits of Multiple Sequence Reconstruction from Substrings*
(`arXiv:2305.05820v1`): Paley–Zygmund inequality (Eq. (9)), partner-coordinate probability
formulas, single-crossover splicing (`spliceSeq`, `spliceEnsemble`), boundary errata counterexamples
(`errata_spliceEnsemble_zero_sameUpToRelabeling`, `errata_eventD_not_subset_errorEvent`), moments
of $V$ and $V^\circ$, and the first converse regime $\beta < 2\alpha + 1$.

## Main declarations

- `Papers.arxiv_2305_05820.sourceProb_pos_ge_sq_integral_div`,
  `Papers.arxiv_2305_05820.sourceProb_forall_mem_partner`,
  `Papers.arxiv_2305_05820.sourceProb_eq_and_two_ne`,
  `Papers.arxiv_2305_05820.sourceProb_le_two_pow_of_two_row_constraints`,
  `Papers.arxiv_2305_05820.sourceProb_three_kmerAt_eq_le`,
  `Papers.arxiv_2305_05820.sourceProb_four_kmerAt_eq_le`
- `Papers.arxiv_2305_05820.kmerSupport`, `Papers.arxiv_2305_05820.shiftIdx`,
  `Papers.arxiv_2305_05820.spliceSeq`, `Papers.arxiv_2305_05820.spliceEnsemble`,
  `Papers.arxiv_2305_05820.spectrum_spliceEnsemble_eq`,
  `Papers.arxiv_2305_05820.mem_errorEvent_of_flanked_samePos_match`,
  `Papers.arxiv_2305_05820.errata_spliceEnsemble_zero_sameUpToRelabeling`,
  `Papers.arxiv_2305_05820.errata_eventD_not_subset_errorEvent`
- `Papers.arxiv_2305_05820.samePosCount`, `Papers.arxiv_2305_05820.flankedSamePosCount`,
  `Papers.arxiv_2305_05820.integral_samePosCount`,
  `Papers.arxiv_2305_05820.integral_flankedSamePosCount`,
  `Papers.arxiv_2305_05820.integral_sq_samePosCount_le`,
  `Papers.arxiv_2305_05820.not_isFeasiblePair_of_lt_two_mul_add_one`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.05820v1`): Section IV (lines
487–491, single-crossover splicing) and Section V (`\label{sec:converse}`, lines 713–782, Eq. (9),
$Z_{i,j,a}$, $V$, Eq. (10), and $\beta < 2\alpha + 1$).

## Formalization Notes

`errata_spliceEnsemble_zero_sameUpToRelabeling` and `errata_eventD_not_subset_errorEvent` document
`README.md#formalization-notes` §3 (`main.tex` lines 487–491, 742–743): boundary splicing ($a = 0$)
merely relabels
$\mathbf{x}_i, \mathbf{x}_j$ and $\mathcal{D} \not\subseteq \mathcal{E}$ ($m=2,n=3,k=2$).
Interior flanked matches (`flankedSamePosCount`) give $V^\circ > 0 \implies \mathcal{X} \in
\mathcal{E}$ and preserve $\beta < 2\alpha + 1$.
-/

public section

namespace Papers.arxiv_2305_05820

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Paley–Zygmund inequality and partner-coordinate probability formulas -/

/-- **Paley–Zygmund inequality** on `sourceMeasure m n` (`main.tex` lines 744–749). -/
theorem sourceProb_pos_ge_sq_integral_div {m n : ℕ} (V : SeqEnsemble m n → ℝ)
    (hpos : 0 < ∫ X, V X ∂(sourceMeasure m n)) :
    (∫ X, V X ∂(sourceMeasure m n)) ^ 2 / (∫ X, (V X) ^ 2 ∂(sourceMeasure m n)) ≤
      sourceProb m n {X | 0 < V X} := by
  have hL2 : MemLp V 2 (sourceMeasure m n) := MemLp.of_discrete
  simpa [sourceProb_def] using
    (paley_zygmund_ratio_le_cantelli_ratio hL2 hpos le_rfl (by norm_num : (0 : ℝ) < 1)).trans
      (cantelli_paley_zygmund_gt hL2 hpos (by norm_num : (0 : ℝ) < 1))
/-- Linearity of expectation over a `Finset` with respect to `sourceMeasure m n`. -/
theorem integral_finset_sum_sourceMeasure {m n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SeqEnsemble m n → ℝ) :
    ∫ X, (∑ a ∈ s, f a X) ∂(sourceMeasure m n) =
      ∑ a ∈ s, ∫ X, f a X ∂(sourceMeasure m n) := by
  simp_rw [integral_sourceMeasure]; rw [Finset.sum_comm, Finset.sum_div]
/-- Monotonicity of expectation with respect to `sourceMeasure m n`. -/
theorem integral_mono_sourceMeasure {m n : ℕ} {f g : SeqEnsemble m n → ℝ}
    (h : ∀ X, f X ≤ g X) :
    ∫ X, f X ∂(sourceMeasure m n) ≤ ∫ X, g X ∂(sourceMeasure m n) := by
  simp_rw [integral_sourceMeasure]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun X _ ↦ h X) (by positivity)
/-- Expecting a `{0, 1}`-valued indicator under `sourceMeasure m n` equals `sourceProb`. -/
theorem integral_indicator_eq_sourceProb {m n : ℕ} (P : SeqEnsemble m n → Prop)
    [DecidablePred P] :
    ∫ X, (if P X then (1 : ℝ) else 0) ∂(sourceMeasure m n) = sourceProb m n {X | P X} := by
  rw [integral_sourceMeasure, sourceProb_eq_card_div]; simp
/-- If $I \subseteq \mathrm{Fin}\ m \times \mathrm{Fin}\ n$ has $\varphi(p) \notin I$ for all
$p \in I$, then $2^{m n - |I|}$ ensembles satisfy the partner constraint on $I$. -/
theorem card_filter_ensemble_partner {m n : ℕ} (I : Finset (Fin m × Fin n))
    (φ : Fin m × Fin n → Fin m × Fin n) (flip : Fin m × Fin n → Bool)
    (hφ : ∀ p ∈ I, φ p ∉ I) :
    (Finset.univ.filter fun X : SeqEnsemble m n ↦ ∀ p ∈ I,
      X p.1 p.2 = if flip p then !X (φ p).1 (φ p).2 else X (φ p).1 (φ p).2).card =
      2 ^ (m * n - I.card) := by
  classical
  let P : SeqEnsemble m n → Prop := fun X ↦
    ∀ p ∈ I, X p.1 p.2 = if flip p then !X (φ p).1 (φ p).2 else X (φ p).1 (φ p).2
  let e : {X : SeqEnsemble m n // P X} ≃ ({p : Fin m × Fin n // p ∉ I} → Bool) :=
    { toFun := fun X q ↦ X.1 q.1.1 q.1.2
      invFun := fun g ↦ ⟨fun i r ↦ if hp : (i, r) ∈ I then
          if flip (i, r) then !g ⟨φ (i, r), hφ (i, r) hp⟩ else g ⟨φ (i, r), hφ (i, r) hp⟩
        else g ⟨(i, r), hp⟩, fun p hp ↦ by have hnot : φ p ∉ I := hφ p hp; simp [hp, hnot]⟩
      left_inv := fun ⟨X, hX⟩ ↦ by ext i r; by_cases hp : (i, r) ∈ I <;> simp [hp, hX (i, r)]
      right_inv := fun g ↦ by ext ⟨⟨i, r⟩, hp⟩; simp [hp] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at hcard; exact hcard
/-- Exact probability $2^{-|I|}$ of a partner match/flip constraint for $\varphi(p) \notin I$. -/
theorem sourceProb_forall_mem_partner {m n : ℕ} (I : Finset (Fin m × Fin n))
    (φ : Fin m × Fin n → Fin m × Fin n) (flip : Fin m × Fin n → Bool)
    (hφ : ∀ p ∈ I, φ p ∉ I) :
    sourceProb m n {X | ∀ p ∈ I,
      X p.1 p.2 = if flip p then !X (φ p).1 (φ p).2 else X (φ p).1 (φ p).2} =
      ((2 : ℝ) ^ I.card)⁻¹ := by
  have hle : I.card ≤ m * n := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ I
  rw [sourceProb_eq_card_div]
  simp only [Set.mem_ofPred_eq, card_filter_ensemble_partner I φ flip hφ]; push_cast
  have hpow : (2 : ℝ) ^ (m * n) = (2 : ℝ) ^ (m * n - I.card) * (2 : ℝ) ^ I.card := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]; field_simp [(by positivity : (2 : ℝ) ^ (m * n - I.card) ≠ 0)]
/-- Exact probability $2^{-|I|}$ of an unflipped partner-equality event. -/
theorem sourceProb_forall_mem_partner_eq {m n : ℕ} (I : Finset (Fin m × Fin n))
    (φ : Fin m × Fin n → Fin m × Fin n) (hφ : ∀ p ∈ I, φ p ∉ I) :
    sourceProb m n {X | ∀ p ∈ I, X p.1 p.2 = X (φ p).1 (φ p).2} = ((2 : ℝ) ^ I.card)⁻¹ := by
  simpa using sourceProb_forall_mem_partner I φ (fun _ ↦ false) hφ
private lemma bool_ne_iff_eq_not (b₁ b₂ : Bool) : b₁ ≠ b₂ ↔ b₁ = !b₂ := by
  cases b₁ <;> cases b₂ <;> simp
/-- Exact probability $\frac{1}{4} 2^{-|S|}$ of $|S|$ row-$i$/row-$j$ equalities plus two
flanking inequalities at $u_0 \ne u_1 \notin S$. -/
theorem sourceProb_eq_and_two_ne {m n : ℕ} {i j : Fin m} (hij : i ≠ j)
    (S : Finset (Fin n)) (ψ : Fin n → Fin n) {u₀ u₁ : Fin n} (v₀ v₁ : Fin n)
    (hu01 : u₀ ≠ u₁) (hu0S : u₀ ∉ S) (hu1S : u₁ ∉ S) :
    sourceProb m n {X | (∀ u ∈ S, X i u = X j (ψ u)) ∧
      X i u₀ ≠ X j v₀ ∧ X i u₁ ≠ X j v₁} = (1 / 4 : ℝ) * ((2 : ℝ) ^ S.card)⁻¹ := by
  classical
  let S' := insert u₀ (insert u₁ S); let I := S'.image fun u ↦ (i, u)
  have hI_card : I.card = S.card + 2 := by
    rw [Finset.card_image_of_injective S' (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_insert_of_notMem (by simp [hu01, hu0S]), Finset.card_insert_of_notMem hu1S]
  let φ : Fin m × Fin n → Fin m × Fin n :=
    fun p ↦ (j, if p.2 = u₀ then v₀ else if p.2 = u₁ then v₁ else ψ p.2)
  let flip : Fin m × Fin n → Bool := fun p ↦ decide (p.2 = u₀ ∨ p.2 = u₁)
  have hφ : ∀ p ∈ I, φ p ∉ I := by
    intro p _ hmem; rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩; exact hij (Prod.mk.inj hu).1
  have hset : {X : SeqEnsemble m n | (∀ u ∈ S, X i u = X j (ψ u)) ∧
      X i u₀ ≠ X j v₀ ∧ X i u₁ ≠ X j v₁} = {X | ∀ p ∈ I,
      X p.1 p.2 = if flip p then !X (φ p).1 (φ p).2 else X (φ p).1 (φ p).2} := by
    ext X; simp only [Set.mem_ofPred_eq, I, S', Finset.forall_mem_image, Finset.forall_mem_insert,
      flip, φ, bool_ne_iff_eq_not]
    refine ⟨fun ⟨hS, h0, h1⟩ ↦ ⟨by simp [h0], by simp [hu01.symm, h1], fun u hu ↦ ?_⟩,
      fun ⟨h0, h1, hS⟩ ↦ ⟨fun u hu ↦ ?_, by simpa using h0, by simpa [hu01.symm] using h1⟩⟩
    · simp [show u ≠ u₀ from fun h ↦ hu0S (h ▸ hu), show u ≠ u₁ from fun h ↦ hu1S (h ▸ hu),
        hS u hu]
    · simpa [show u ≠ u₀ from fun h ↦ hu0S (h ▸ hu), show u ≠ u₁ from fun h ↦ hu1S (h ▸ hu)]
        using hS u hu
  rw [hset, sourceProb_forall_mem_partner I φ flip hφ, hI_card, pow_add, mul_inv]; ring
/-- Exact probability $2^{-|S|}$ of $|S|$ coordinate equalities between rows $i \ne j$. -/
theorem sourceProb_forall_single_row_eq {m n : ℕ} {i j : Fin m} (hij : i ≠ j)
    (S : Finset (Fin n)) (ψ : Fin n → Fin n) :
    sourceProb m n {X | ∀ u ∈ S, X i u = X j (ψ u)} = ((2 : ℝ) ^ S.card)⁻¹ := by
  classical
  let I := S.image fun u ↦ (i, u); let φ : Fin m × Fin n → Fin m × Fin n := fun p ↦ (j, ψ p.2)
  have hφ : ∀ p ∈ I, φ p ∉ I := by
    intro p _ hmem; rcases Finset.mem_image.mp hmem with ⟨u, _, hu⟩; exact hij (Prod.mk.inj hu).1
  have hset : {X : SeqEnsemble m n | ∀ u ∈ S, X i u = X j (ψ u)} =
      {X | ∀ p ∈ I, X p.1 p.2 = X (φ p).1 (φ p).2} := by ext X; simp [I, φ]
  rw [hset, sourceProb_forall_mem_partner_eq I φ hφ,
    Finset.card_image_of_injective S (fun _ _ h ↦ (Prod.mk.inj h).2)]
/-- Upper bound $\Pr(E) \le 2^{-|S|}$ for $|S|$ coordinate equalities between rows $i \ne j$. -/
theorem sourceProb_le_two_pow_of_single_row {m n : ℕ} {i j : Fin m} (hij : i ≠ j)
    (S : Finset (Fin n)) (ψ : Fin n → Fin n) {E : Set (SeqEnsemble m n)}
    (hE : ∀ X ∈ E, ∀ u ∈ S, X i u = X j (ψ u)) :
    sourceProb m n E ≤ ((2 : ℝ) ^ S.card)⁻¹ :=
  (sourceProb_mono (T := {X | ∀ u ∈ S, X i u = X j (ψ u)}) hE).trans
    (sourceProb_forall_single_row_eq hij S ψ).le
/-- Upper bound $\Pr(E) \le 2^{-(|S_1| + |S_2|)}$ for two-row coordinate constraints with
$\{u_1, u_2\} \cap \{v_1, v_2\} = \emptyset$. -/
theorem sourceProb_le_two_pow_of_two_row_constraints {m n : ℕ} {u₁ v₁ u₂ v₂ : Fin m}
    (hu₁₂ : u₁ ≠ u₂) (hv₁u₁ : v₁ ≠ u₁) (hv₁u₂ : v₁ ≠ u₂) (hv₂u₁ : v₂ ≠ u₁) (hv₂u₂ : v₂ ≠ u₂)
    (S₁ S₂ : Finset (Fin n)) (ψ₁ ψ₂ : Fin n → Fin n) {E : Set (SeqEnsemble m n)}
    (hE : ∀ X ∈ E, (∀ r ∈ S₁, X u₁ r = X v₁ (ψ₁ r)) ∧ (∀ r ∈ S₂, X u₂ r = X v₂ (ψ₂ r))) :
    sourceProb m n E ≤ ((2 : ℝ) ^ (S₁.card + S₂.card))⁻¹ := by
  classical
  let I₁ := S₁.image fun r ↦ (u₁, r); let I₂ := S₂.image fun r ↦ (u₂, r); let I := I₁ ∪ I₂
  have hdisj : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨r₂, _, hr₂⟩; exact hu₁₂ (Prod.mk.inj hr₂).1.symm
  have hI_card : I.card = S₁.card + S₂.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective S₁ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_image_of_injective S₂ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  let φ : Fin m × Fin n → Fin m × Fin n :=
    fun x ↦ if x.1 = u₁ then (v₁, ψ₁ x.2) else (v₂, ψ₂ x.2)
  have hφ : ∀ x ∈ I, φ x ∉ I := by
    intro x hx hmem; simp only [I, I₁, I₂, Finset.mem_union, Finset.mem_image] at hx hmem
    rcases hx with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩ <;> rcases hmem with ⟨r', _, hr'⟩ | ⟨r', _, hr'⟩ <;>
      simp only [φ, ↓reduceIte, Ne.symm hu₁₂, Prod.mk.injEq] at hr' <;>
      first | exact hv₁u₁ hr'.1.symm | exact hv₁u₂ hr'.1.symm |
        exact hv₂u₁ hr'.1.symm | exact hv₂u₂ hr'.1.symm
  have hsub : E ⊆ {X | ∀ x ∈ I, X x.1 x.2 = X (φ x).1 (φ x).2} := by
    intro X hX x hx; rcases hE X hX with ⟨hX₁, hX₂⟩; rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · rcases Finset.mem_image.mp hx₁ with ⟨r, hr, rfl⟩; simp [φ, hX₁ r hr]
    · rcases Finset.mem_image.mp hx₂ with ⟨r, hr, rfl⟩; simp [φ, Ne.symm hu₁₂, hX₂ r hr]
  exact (sourceProb_mono hsub).trans (by rw [sourceProb_forall_mem_partner_eq I φ hφ, hI_card])
/-- Support finset $[a, a + k) \subseteq \mathrm{Fin}\ n$ of a $k$-mer window at position $a$. -/
def kmerSupport {n : ℕ} (k : ℕ) (a : Fin (n + 1 - k)) : Finset (Fin n) :=
  Finset.univ.image fun r : Fin k ↦ ⟨a.val + r.val, by omega⟩
/-- Definitional equation for `kmerSupport`. -/
theorem kmerSupport_def {n : ℕ} (k : ℕ) (a : Fin (n + 1 - k)) :
    kmerSupport k a = Finset.univ.image fun r : Fin k ↦ ⟨a.val + r.val, by omega⟩ := by rfl
/-- Membership characterization for `kmerSupport k a`. -/
@[simp] theorem mem_kmerSupport {n k : ℕ} {a : Fin (n + 1 - k)} {u : Fin n} :
    u ∈ kmerSupport k a ↔ a.val ≤ u.val ∧ u.val < a.val + k := by
  simp only [kmerSupport_def, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨by rintro ⟨r, rfl⟩; dsimp; omega,
    fun ⟨h1, h2⟩ ↦ ⟨⟨u.val - a.val, by omega⟩, by ext; dsimp; omega⟩⟩
/-- Cardinality of the $k$-mer support window `kmerSupport k a` equals `k`. -/
@[simp] theorem card_kmerSupport {n : ℕ} (k : ℕ) (a : Fin (n + 1 - k)) :
    (kmerSupport k a).card = k := by
  rw [kmerSupport_def, Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ by
    ext; have hv := congr_arg Fin.val h; dsimp at hv; omega), Finset.card_univ, Fintype.card_fin]
/-- Two $k$-mer support windows $[a, a + k)$ and $[b, b + k)$ are disjoint when non-overlapping. -/
theorem disjoint_kmerSupport_of_not_overlap {n k : ℕ} {a b : Fin (n + 1 - k)}
    (hno : ¬ (a.val < b.val + k ∧ b.val < a.val + k)) :
    Disjoint (kmerSupport k a) (kmerSupport k b) := by
  rw [Finset.disjoint_left]; intro u hua hub; rw [mem_kmerSupport] at hua hub; omega
/-- Coordinate shift map from window $a$ to window $c$. -/
def shiftIdx {n k : ℕ} (a c : Fin (n + 1 - k)) (u : Fin n) : Fin n :=
  if h : c.val + (u.val - a.val) < n then ⟨c.val + (u.val - a.val), h⟩ else u
/-- Definitional equation for `shiftIdx`. -/
theorem shiftIdx_def {n k : ℕ} (a c : Fin (n + 1 - k)) (u : Fin n) : shiftIdx a c u =
    if h : c.val + (u.val - a.val) < n then ⟨c.val + (u.val - a.val), h⟩ else u := by rfl
/-- Characterization of $\mathbf{x}(a) = \mathbf{y}(c)$ via `shiftIdx a c` on `kmerSupport`. -/
theorem kmerAt_eq_iff_forall_kmerSupport {n k : ℕ} {x y : Seq n} (a c : Fin (n + 1 - k)) :
    kmerAt k x a = kmerAt k y c ↔ ∀ u ∈ kmerSupport k a, x u = y (shiftIdx a c u) := by
  constructor
  · intro h u hu
    have hu' := mem_kmerSupport.mp hu; have hlt : c.val + (u.val - a.val) < n := by omega
    have hr := congr_fun h ⟨u.val - a.val, by omega⟩
    simp only [shiftIdx_def, hlt, ↓reduceDIte, kmerAt_apply] at hr ⊢
    convert hr using 2; ext; dsimp; omega
  · intro h; ext r
    have hr := h ⟨a.val + r.val, by omega⟩ (by rw [mem_kmerSupport]; dsimp; omega)
    have hlt : c.val + (a.val + r.val - a.val) < n := by omega
    simp only [shiftIdx_def, hlt, ↓reduceDIte] at hr; simp only [kmerAt_apply]
    convert hr using 2; ext; dsimp; omega
/-- Same-position $k$-mer equality $\mathbf{x}(a) = \mathbf{y}(a)$ implies pointwise agreement
on `kmerSupport k a`. -/
theorem eq_on_kmerSupport_of_kmerAt_eq {n k : ℕ} {x y : Seq n} {a : Fin (n + 1 - k)}
    (h : kmerAt k x a = kmerAt k y a) {u : Fin n} (hu : u ∈ kmerSupport k a) : x u = y u := by
  have hu' := mem_kmerSupport.mp hu; have hr := (kmerAt_eq_iff_forall_kmerSupport a a).mp h u hu
  have hlt : a.val + (u.val - a.val) < n := by omega
  simp only [shiftIdx_def, hlt, ↓reduceDIte] at hr; convert hr using 2; ext; dsimp; omega
/-- Extending a row-$r_1$/row-$r_2$ coordinate constraint on $S$ by a disjoint $k$-mer window. -/
theorem forall_union_kmerSupport_eq {m n k : ℕ} {r₁ r₂ : Fin m} {E : Set (SeqEnsemble m n)}
    {S : Finset (Fin n)} [DecidablePred (· ∈ S)] {ψ : Fin n → Fin n} {w w' : Fin (n + 1 - k)}
    (hd : Disjoint S (kmerSupport k w)) (hS : ∀ X ∈ E, ∀ u ∈ S, X r₁ u = X r₂ (ψ u))
    (hw : ∀ X ∈ E, kmerAt k (X r₁) w = kmerAt k (X r₂) w') :
    ∀ X ∈ E, ∀ u ∈ S ∪ kmerSupport k w,
      X r₁ u = X r₂ (if u ∈ S then ψ u else shiftIdx w w' u) := by
  intro X hX u hu; rcases Finset.mem_union.mp hu with huS | huw
  · simp [huS, hS X hX u huS]
  · simp [Finset.disjoint_right.mp hd huw,
      (kmerAt_eq_iff_forall_kmerSupport w w').mp (hw X hX) u huw]
/-- Upper bound $\Pr(E) \le 2^{-3k}$ for three pairwise disjoint $k$-mer window matches. -/
theorem sourceProb_three_kmerAt_eq_le {m n k : ℕ} {r₁ r₂ : Fin m} (hr : r₁ ≠ r₂)
    (w₁ w₂ w₃ w₁' w₂' w₃' : Fin (n + 1 - k))
    (hd12 : Disjoint (kmerSupport k w₁) (kmerSupport k w₂))
    (hd13 : Disjoint (kmerSupport k w₁) (kmerSupport k w₃))
    (hd23 : Disjoint (kmerSupport k w₂) (kmerSupport k w₃)) {E : Set (SeqEnsemble m n)}
    (hE : ∀ X ∈ E, kmerAt k (X r₁) w₁ = kmerAt k (X r₂) w₁' ∧
      kmerAt k (X r₁) w₂ = kmerAt k (X r₂) w₂' ∧ kmerAt k (X r₁) w₃ = kmerAt k (X r₂) w₃') :
    sourceProb m n E ≤ ((2 : ℝ) ^ (3 * k))⁻¹ := by
  classical
  have hd3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  rw [← show (kmerSupport k w₁ ∪ kmerSupport k w₂ ∪ kmerSupport k w₃).card = 3 * k by
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd12,
      card_kmerSupport, card_kmerSupport, card_kmerSupport]; ring]
  exact sourceProb_le_two_pow_of_single_row hr _ _ (forall_union_kmerSupport_eq hd3
    (forall_union_kmerSupport_eq hd12
      (fun X hX ↦ (kmerAt_eq_iff_forall_kmerSupport _ _).mp (hE X hX).1)
      (fun X hX ↦ (hE X hX).2.1)) (fun X hX ↦ (hE X hX).2.2))
/-- Upper bound $\Pr(E) \le 2^{-4k}$ for four pairwise disjoint $k$-mer window matches. -/
theorem sourceProb_four_kmerAt_eq_le {m n k : ℕ} {r₁ r₂ : Fin m} (hr : r₁ ≠ r₂)
    (w₁ w₂ w₃ w₄ w₁' w₂' w₃' w₄' : Fin (n + 1 - k))
    (hd12 : Disjoint (kmerSupport k w₁) (kmerSupport k w₂))
    (hd34 : Disjoint (kmerSupport k w₃) (kmerSupport k w₄))
    (hd13 : Disjoint (kmerSupport k w₁) (kmerSupport k w₃))
    (hd14 : Disjoint (kmerSupport k w₁) (kmerSupport k w₄))
    (hd23 : Disjoint (kmerSupport k w₂) (kmerSupport k w₃))
    (hd24 : Disjoint (kmerSupport k w₂) (kmerSupport k w₄)) {E : Set (SeqEnsemble m n)}
    (hE : ∀ X ∈ E, kmerAt k (X r₁) w₁ = kmerAt k (X r₂) w₁' ∧
      kmerAt k (X r₁) w₂ = kmerAt k (X r₂) w₂' ∧ kmerAt k (X r₁) w₃ = kmerAt k (X r₂) w₃' ∧
      kmerAt k (X r₁) w₄ = kmerAt k (X r₂) w₄') :
    sourceProb m n E ≤ ((2 : ℝ) ^ (4 * k))⁻¹ := by
  classical
  let S₃ := kmerSupport k w₁ ∪ kmerSupport k w₂ ∪ kmerSupport k w₃
  have hd3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  have hd4 : Disjoint S₃ (kmerSupport k w₄) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩
  rw [← show (S₃ ∪ kmerSupport k w₄).card = 4 * k by
    rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd12, card_kmerSupport, card_kmerSupport,
      card_kmerSupport, card_kmerSupport]; ring]
  exact sourceProb_le_two_pow_of_single_row hr _ _ (forall_union_kmerSupport_eq hd4
    (forall_union_kmerSupport_eq hd3 (forall_union_kmerSupport_eq hd12
      (fun X hX ↦ (kmerAt_eq_iff_forall_kmerSupport _ _).mp (hE X hX).1)
      (fun X hX ↦ (hE X hX).2.1)) (fun X hX ↦ (hE X hX).2.2.1))
    (fun X hX ↦ (hE X hX).2.2.2))

/-! ### 2. Single-crossover splicing and boundary errata counterexamples -/

/-- Single-crossover spliced sequence (`main.tex` line 488). -/
def spliceSeq {n : ℕ} (x y : Seq n) (a : ℕ) : Seq n := fun r ↦ if r.val < a then x r else y r
/-- Definitional equation for `spliceSeq`. -/
theorem spliceSeq_def {n : ℕ} (x y : Seq n) (a : ℕ) :
    spliceSeq x y a = fun r ↦ if r.val < a then x r else y r := by rfl
/-- Coordinatewise evaluation of `spliceSeq x y a`. -/
@[simp] theorem spliceSeq_apply {n : ℕ} (x y : Seq n) (a : ℕ) (r : Fin n) :
    spliceSeq x y a r = if r.val < a then x r else y r := by rfl
/-- Splicing at boundary position $a = 0$ returns the second sequence `y`. -/
@[simp] theorem spliceSeq_zero {n : ℕ} (x y : Seq n) : spliceSeq x y 0 = y := by
  ext r; simp [spliceSeq_apply]
/-- Splicing a sequence `x` with itself returns `x`. -/
@[simp] theorem spliceSeq_self {n : ℕ} (x : Seq n) (a : ℕ) : spliceSeq x x a = x := by
  ext r; simp [spliceSeq_apply]
/-- Single-crossover spliced ensemble $\tilde{\mathcal{X}}$ (`main.tex` lines 487–491). -/
def spliceEnsemble {m n : ℕ} (X : SeqEnsemble m n) (i j : Fin m) (a : ℕ) : SeqEnsemble m n :=
  fun r ↦ if r = i then spliceSeq (X i) (X j) a
    else if r = j then spliceSeq (X j) (X i) a else X r
/-- Definitional equation for `spliceEnsemble`. -/
theorem spliceEnsemble_def {m n : ℕ} (X : SeqEnsemble m n) (i j : Fin m) (a : ℕ) :
    spliceEnsemble X i j a = fun r ↦ if r = i then spliceSeq (X i) (X j) a
      else if r = j then spliceSeq (X j) (X i) a else X r := by rfl
/-- Sequencewise evaluation of `spliceEnsemble X i j a`. -/
@[simp] theorem spliceEnsemble_apply {m n : ℕ} (X : SeqEnsemble m n) (i j : Fin m) (a : ℕ)
    (r : Fin m) : spliceEnsemble X i j a r = if r = i then spliceSeq (X i) (X j) a
      else if r = j then spliceSeq (X j) (X i) a else X r := by rfl
private lemma kp1merAt_spliceSeq_of_lt {n k : ℕ} {x y : Seq n} {a : Fin (n + 1 - k)}
    (hmatch : kmerAt k x a = kmerAt k y a) {b : Fin (n - k)} (hba : b.val < a.val) :
    kp1merAt k (spliceSeq x y a.val) b = kp1merAt k x b := by
  ext r; simp only [kp1merAt_apply, spliceSeq_apply]; split_ifs with hlt
  · rfl
  · have hxy := congr_fun hmatch ⟨b.val + r.val - a.val, by omega⟩; simp only [kmerAt_apply] at hxy
    simpa [show a.val + (b.val + r.val - a.val) = b.val + r.val by omega] using hxy.symm
private lemma kp1merAt_spliceSeq_of_le {n k : ℕ} (x y : Seq n) (a : ℕ)
    (b : Fin (n - k)) (hab : a ≤ b.val) : kp1merAt k (spliceSeq x y a) b = kp1merAt k y b := by
  ext r; simp only [kp1merAt_apply, spliceSeq_apply]; simp [show ¬ (b.val + r.val < a) by omega]
/-- Single-crossover splicing at a shared $k$-mer preserves the $(k+1)$-mer spectrum. -/
theorem spectrum_spliceEnsemble_eq {m n k : ℕ} (X : SeqEnsemble m n) (i j : Fin m)
    (a : Fin (n + 1 - k)) (hmatch : kmerAt k (X i) a = kmerAt k (X j) a) :
    spectrum k (spliceEnsemble X i j a.val) = spectrum k X := by
  by_cases hij : i = j
  · subst hij; rw [show spliceEnsemble X i i a.val = X by
      ext r s; by_cases h : r = i <;> simp [spliceEnsemble_apply, h]]
  · ext e; simp only [mem_spectrum]; constructor
    · rintro ⟨r, b, rfl⟩; by_cases hri : r = i
      · subst hri; simp only [spliceEnsemble_apply, ↓reduceIte]; by_cases hba : b.val < a.val
        · exact ⟨r, b, (kp1merAt_spliceSeq_of_lt hmatch hba).symm⟩
        · exact ⟨j, b, (kp1merAt_spliceSeq_of_le (X r) (X j) a.val b (by omega)).symm⟩
      · by_cases hrj : r = j
        · subst hrj; simp only [spliceEnsemble_apply, hri, ↓reduceIte]; by_cases hba : b.val < a.val
          · exact ⟨r, b, (kp1merAt_spliceSeq_of_lt hmatch.symm hba).symm⟩
          · exact ⟨i, b, (kp1merAt_spliceSeq_of_le (X r) (X i) a.val b (by omega)).symm⟩
        · simp only [spliceEnsemble_apply, hri, hrj, ↓reduceIte]; exact ⟨r, b, rfl⟩
    · rintro ⟨r, b, rfl⟩; by_cases hri : r = i
      · subst hri; by_cases hba : b.val < a.val
        · exact ⟨r, b, by simp [spliceEnsemble_apply, kp1merAt_spliceSeq_of_lt hmatch hba]⟩
        · exact ⟨j, b, by simp [spliceEnsemble_apply, Ne.symm hij,
            kp1merAt_spliceSeq_of_le (X j) (X r) a.val b (by omega)]⟩
      · by_cases hrj : r = j
        · subst hrj; by_cases hba : b.val < a.val
          · exact ⟨r, b, by
              simp [spliceEnsemble_apply, hri, kp1merAt_spliceSeq_of_lt hmatch.symm hba]⟩
          · exact ⟨i, b, by
              simp [spliceEnsemble_apply, kp1merAt_spliceSeq_of_le (X i) (X r) a.val b (by omega)]⟩
        · exact ⟨r, b, by simp [spliceEnsemble_apply, hri, hrj]⟩
/-- **Errata counterexample 1**: Boundary splicing at $a = 0$ swaps $\mathbf{x}_i, \mathbf{x}_j$. -/
theorem errata_spliceEnsemble_zero_sameUpToRelabeling {m n : ℕ} (X : SeqEnsemble m n)
    (i j : Fin m) : SameUpToRelabeling X (spliceEnsemble X i j 0) := by
  rw [sameUpToRelabeling_iff]; refine ⟨Equiv.swap i j, ?_⟩; ext r s; by_cases hri : r = i
  · subst hri; simp [spliceEnsemble_apply]
  · by_cases hrj : r = j
    · subst hrj; simp [spliceEnsemble_apply, hri]
    · simp [spliceEnsemble_apply, hri, hrj, Equiv.swap_apply_of_ne_of_ne]
/-- **Errata counterexample 2**: Event $\mathcal{D} \not\subseteq \mathcal{E}$ (`main.tex`
lines 489, 743). -/
theorem errata_eventD_not_subset_errorEvent : ¬ (eventD 2 3 2 ⊆ errorEvent 2 3 2) := by
  let X : SeqEnsemble 2 3 := fun i r ↦ decide (i.val = 1 ∧ r.val = 2)
  have hD : X ∈ eventD 2 3 2 := by
    rw [mem_eventD]; refine ⟨0, 1, ⟨0, by omega⟩, by simp, ?_⟩; ext r; fin_cases r <;> simp [X]
  have hkp : ∀ (y : Seq 3) (j : Fin (3 - 2)), kp1merAt 2 y j = y := fun y j ↦ by
    ext r; simp only [kp1merAt_apply]; congr 1; ext; dsimp; have := j.isLt; omega
  have hspec_iff : ∀ (Y : SeqEnsemble 2 3) (e : Seq 3),
      e ∈ spectrum 2 Y ↔ e = Y 0 ∨ e = Y 1 := fun Y e ↦ by
    rw [mem_spectrum]; constructor
    · rintro ⟨i, j, rfl⟩; rw [hkp]; fin_cases i <;> simp
    · rintro (rfl | rfl) <;>
        [exact ⟨0, ⟨0, by omega⟩, hkp _ _⟩; exact ⟨1, ⟨0, by omega⟩, hkp _ _⟩]
  have hne : X 0 ≠ X 1 := fun h ↦ by have hv := congr_fun h ⟨2, by omega⟩; simp [X] at hv
  have hrec : Reconstructs 2 X := by
    rw [reconstructs_iff]; intro X' hspec
    have h0 := (hspec_iff X' (X 0)).mp (hspec ▸ (hspec_iff X (X 0)).mpr (Or.inl rfl))
    have h1 := (hspec_iff X' (X 1)).mp (hspec ▸ (hspec_iff X (X 1)).mpr (Or.inr rfl))
    rw [sameUpToRelabeling_iff]; rcases h0 with h00 | h01 <;> rcases h1 with h10 | h11
    · exact absurd (h00.trans h10.symm) hne
    · refine ⟨Equiv.refl (Fin 2), ?_⟩; ext i r; fin_cases i <;> simp [← h00, ← h11]
    · refine ⟨Equiv.swap 0 1, ?_⟩; ext i r; fin_cases i <;> simp [← h01, ← h10]
    · exact absurd (h01.trans h11.symm) hne
  exact fun hsub ↦ (mem_errorEvent.mp (hsub hD)) hrec
/-- Replacing two sequences `X i, X j` with `y₁, y₂` breaks relabeling when `y₁ ∉ {X i, X j}`. -/
theorem not_sameUpToRelabeling_of_updatePair {m n : ℕ} (X : SeqEnsemble m n)
    (i j : Fin m) (y₁ y₂ : Seq n) (hyi : y₁ ≠ X i) (hyj : y₁ ≠ X j) :
    ¬ SameUpToRelabeling X (fun r ↦ if r = i then y₁ else if r = j then y₂ else X r) := by
  rw [sameUpToRelabeling_iff]; rintro ⟨σ, hσ⟩
  let X' : SeqEnsemble m n := fun r ↦ if r = i then y₁ else if r = j then y₂ else X r
  have hsum_eq : (∑ r : Fin m, if X' r = y₁ then (1 : ℕ) else 0) =
      ∑ r : Fin m, if X r = y₁ then (1 : ℕ) else 0 := by
    rw [show X' = X ∘ σ from hσ]; exact Equiv.sum_comp σ (fun x ↦ if X x = y₁ then (1 : ℕ) else 0)
  have hlt : (∑ r : Fin m, if X r = y₁ then (1 : ℕ) else 0) <
      ∑ r : Fin m, if X' r = y₁ then (1 : ℕ) else 0 := by
    refine Finset.sum_lt_sum (fun r _ ↦ ?_) ⟨i, Finset.mem_univ i, by simp [X', hyi.symm]⟩
    by_cases hri : r = i <;> [simp [X', hri, hyi.symm];
      by_cases hrj : r = j <;> simp [X', hri, hrj, hyj.symm]]
  omega
/-- At an interior window $0 < a < n - k$ with differing flanks, splicing is non-relabeling. -/
theorem not_sameUpToRelabeling_spliceEnsemble {m n k : ℕ} (X : SeqEnsemble m n)
    (i j : Fin m) (a : Fin (n + 1 - k)) (ha0 : 0 < a.val) (hak : a.val < n - k)
    (hleft : X i ⟨a.val - 1, by omega⟩ ≠ X j ⟨a.val - 1, by omega⟩)
    (hright : X i ⟨a.val + k, by omega⟩ ≠ X j ⟨a.val + k, by omega⟩) :
    ¬ SameUpToRelabeling X (spliceEnsemble X i j a.val) := by
  rw [spliceEnsemble_def]; apply not_sameUpToRelabeling_of_updatePair X i j
  · intro hEq; have h := congr_fun hEq ⟨a.val + k, by omega⟩
    simp only [spliceSeq_apply, show ¬ (a.val + k < a.val) by omega, ↓reduceIte] at h
    exact hright h.symm
  · intro hEq; have h := congr_fun hEq ⟨a.val - 1, by omega⟩
    simp only [spliceSeq_apply, show a.val - 1 < a.val by omega, ↓reduceIte] at h; exact hleft h
/-- Every interior flanked same-position $k$-mer match forces $\mathcal{X} \in \mathcal{E}$. -/
theorem mem_errorEvent_of_flanked_samePos_match {m n k : ℕ} {X : SeqEnsemble m n}
    (i j : Fin m) (a : Fin (n + 1 - k)) (ha0 : 0 < a.val) (hak : a.val < n - k)
    (hmatch : kmerAt k (X i) a = kmerAt k (X j) a)
    (hleft : X i ⟨a.val - 1, by omega⟩ ≠ X j ⟨a.val - 1, by omega⟩)
    (hright : X i ⟨a.val + k, by omega⟩ ≠ X j ⟨a.val + k, by omega⟩) :
    X ∈ errorEvent m n k := by
  rw [mem_errorEvent, reconstructs_iff]; intro hrec
  exact not_sameUpToRelabeling_spliceEnsemble X i j a ha0 hak hleft hright
    (hrec (spliceEnsemble X i j a.val) (spectrum_spliceEnsemble_eq X i j a hmatch))

/-! ### 3. Moments of $V$ and $V^\circ$ and first converse regime ($\beta < 2\alpha + 1$) -/

/-- Ordered sequence pairs $(i, j) \in \mathrm{Fin}\ m \times \mathrm{Fin}\ m$ with $i < j$. -/
def samePosPairs (m : ℕ) : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 < p.2
/-- Definitional equation for `samePosPairs`. -/
theorem samePosPairs_def (m : ℕ) :
    samePosPairs m = Finset.univ.filter fun p ↦ p.1 < p.2 := by rfl
/-- Membership characterization for `samePosPairs m`. -/
@[simp] theorem mem_samePosPairs {m : ℕ} {p : Fin m × Fin m} :
    p ∈ samePosPairs m ↔ p.1 < p.2 := by simp [samePosPairs_def]
/-- Cardinality of `samePosPairs m` equals $\binom{m}{2}$. -/
@[simp] theorem card_samePosPairs (m : ℕ) : (samePosPairs m).card = Nat.choose m 2 := by
  have h1 : (samePosPairs m).card =
      ∑ j : Fin m, (Finset.univ.filter fun i : Fin m ↦ i < j).card := by
    simp only [samePosPairs_def, Finset.card_filter, ← Finset.univ_product_univ,
      Finset.sum_product_right]
  have h2 : ∀ j : Fin m, (Finset.univ.filter fun i : Fin m ↦ i < j).card = j.val := fun j ↦ by
    rw [show (Finset.univ.filter fun i : Fin m ↦ i < j) = Finset.Iio j by ext i; simp, Fin.card_Iio]
  rw [h1, Finset.sum_congr rfl (fun j _ ↦ h2 j), Fin.sum_univ_eq_sum_range (fun j ↦ j) m,
    Finset.sum_range_id, Nat.choose_two_right]
/-- Indicator $Z_{i,j,a} = \mathbbm{1}_{\mathbf{x}_i(a) = \mathbf{x}_j(a)}$ (`main.tex` l. 741). -/
def samePosIndicator {m n : ℕ} (k : ℕ) (i j : Fin m) (a : Fin (n + 1 - k))
    (X : SeqEnsemble m n) : ℝ := if kmerAt k (X i) a = kmerAt k (X j) a then 1 else 0
/-- Definitional equation for `samePosIndicator`. -/
theorem samePosIndicator_def {m n : ℕ} (k : ℕ) (i j : Fin m) (a : Fin (n + 1 - k))
    (X : SeqEnsemble m n) :
    samePosIndicator k i j a X = if kmerAt k (X i) a = kmerAt k (X j) a then 1 else 0 := by rfl
/-- Total same-position match count $V = \sum_{i < j} \sum_a Z_{i,j,a}$ (`main.tex` line 742). -/
def samePosCount {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) : ℝ :=
  ∑ p ∈ samePosPairs m, ∑ a : Fin (n + 1 - k), samePosIndicator k p.1 p.2 a X
/-- Definitional equation for `samePosCount`. -/
theorem samePosCount_def {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) : samePosCount k X =
    ∑ p ∈ samePosPairs m, ∑ a : Fin (n + 1 - k), samePosIndicator k p.1 p.2 a X := by rfl
/-- Interior window positions $0 < a < n - k$ in $\mathrm{Fin}(n + 1 - k)$. -/
def interiorWindows (n k : ℕ) : Finset (Fin (n + 1 - k)) :=
  Finset.univ.filter fun a : Fin (n + 1 - k) ↦ 0 < a.val ∧ a.val < n - k
/-- Definitional equation for `interiorWindows`. -/
theorem interiorWindows_def (n k : ℕ) : interiorWindows n k =
    Finset.univ.filter fun a : Fin (n + 1 - k) ↦ 0 < a.val ∧ a.val < n - k := by rfl
/-- Membership characterization for `interiorWindows n k`. -/
@[simp] theorem mem_interiorWindows {n k : ℕ} {a : Fin (n + 1 - k)} :
    a ∈ interiorWindows n k ↔ 0 < a.val ∧ a.val < n - k := by simp [interiorWindows_def]
/-- Cardinality of `interiorWindows n k` equals $n - k - 1$ for $k + 1 \le n$. -/
@[simp] theorem card_interiorWindows {n k : ℕ} (hkn : k + 1 ≤ n) :
    (interiorWindows n k).card = n - k - 1 := by
  rw [show interiorWindows n k =
      Finset.Ioo (⟨0, by omega⟩ : Fin (n + 1 - k)) ⟨n - k, by omega⟩ by
    ext a; simp [mem_interiorWindows, Fin.lt_def], Fin.card_Ioo]; dsimp
/-- Indicator $Z^\circ_{i,j,a}$ of an interior flanked same-position $k$-mer match. -/
def flankedSamePosIndicator {m n : ℕ} (k : ℕ) (i j : Fin m) (a : Fin (n + 1 - k))
    (X : SeqEnsemble m n) : ℝ :=
  if h : 0 < a.val ∧ a.val < n - k then
    if kmerAt k (X i) a = kmerAt k (X j) a ∧
        X i ⟨a.val - 1, by omega⟩ ≠ X j ⟨a.val - 1, by omega⟩ ∧
        X i ⟨a.val + k, by omega⟩ ≠ X j ⟨a.val + k, by omega⟩ then 1 else 0 else 0
/-- Definitional equation for `flankedSamePosIndicator`. -/
theorem flankedSamePosIndicator_def {m n : ℕ} (k : ℕ) (i j : Fin m) (a : Fin (n + 1 - k))
    (X : SeqEnsemble m n) : flankedSamePosIndicator k i j a X = if h : 0 < a.val ∧ a.val < n - k
      then if kmerAt k (X i) a = kmerAt k (X j) a ∧ X i ⟨a.val - 1, by omega⟩ ≠
        X j ⟨a.val - 1, by omega⟩ ∧ X i ⟨a.val + k, by omega⟩ ≠ X j ⟨a.val + k, by omega⟩
        then 1 else 0 else 0 := by rfl
/-- Interior flanked same-position match count $V^\circ$. -/
def flankedSamePosCount {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) : ℝ :=
  ∑ p ∈ samePosPairs m, ∑ a : Fin (n + 1 - k), flankedSamePosIndicator k p.1 p.2 a X
/-- Definitional equation for `flankedSamePosCount`. -/
theorem flankedSamePosCount_def {m n : ℕ} (k : ℕ) (X : SeqEnsemble m n) : flankedSamePosCount k X =
    ∑ p ∈ samePosPairs m, ∑ a : Fin (n + 1 - k), flankedSamePosIndicator k p.1 p.2 a X := by rfl
/-- Nonnegativity of `flankedSamePosIndicator`. -/
theorem flankedSamePosIndicator_nonneg {m n k : ℕ} (i j : Fin m) (a : Fin (n + 1 - k))
    (X : SeqEnsemble m n) : 0 ≤ flankedSamePosIndicator k i j a X := by
  rw [flankedSamePosIndicator_def]; split_ifs <;> norm_num
/-- Pointwise domination $Z^\circ_{i,j,a} \le Z_{i,j,a}$. -/
theorem flankedSamePosIndicator_le_samePosIndicator {m n k : ℕ} (i j : Fin m)
    (a : Fin (n + 1 - k)) (X : SeqEnsemble m n) :
    flankedSamePosIndicator k i j a X ≤ samePosIndicator k i j a X := by
  rw [flankedSamePosIndicator_def, samePosIndicator_def]; split_ifs <;> simp_all
/-- Nonnegativity of `flankedSamePosCount` ($V^\circ \ge 0$). -/
theorem flankedSamePosCount_nonneg {m n k : ℕ} (X : SeqEnsemble m n) :
    0 ≤ flankedSamePosCount k X := by
  rw [flankedSamePosCount_def]; exact Finset.sum_nonneg fun p _ ↦
    Finset.sum_nonneg fun a _ ↦ flankedSamePosIndicator_nonneg p.1 p.2 a X
/-- Pointwise domination $V^\circ(\mathcal{X}) \le V(\mathcal{X})$. -/
theorem flankedSamePosCount_le_samePosCount {m n k : ℕ} (X : SeqEnsemble m n) :
    flankedSamePosCount k X ≤ samePosCount k X := by
  rw [flankedSamePosCount_def, samePosCount_def]; exact Finset.sum_le_sum fun p _ ↦
    Finset.sum_le_sum fun a _ ↦ flankedSamePosIndicator_le_samePosIndicator p.1 p.2 a X
/-- Whenever $V^\circ(\mathcal{X}) > 0$, $\mathcal{X} \in \mathcal{E}$. -/
theorem setOf_flankedSamePosCount_pos_subset_errorEvent (m n k : ℕ) :
    {X : SeqEnsemble m n | 0 < flankedSamePosCount k X} ⊆ errorEvent m n k := by
  intro X hX; simp only [Set.mem_ofPred_eq, flankedSamePosCount_def] at hX; contrapose! hX
  refine Finset.sum_nonpos fun p _ ↦ Finset.sum_nonpos fun a _ ↦ ?_
  rw [flankedSamePosIndicator_def]; split_ifs with h1 h2 <;>
    [exact False.elim (hX (mem_errorEvent_of_flanked_samePos_match
      p.1 p.2 a h1.1 h1.2 h2.1 h2.2.1 h2.2.2)); exact le_rfl; exact le_rfl]
/-- Exact first moment $\mathbb{E}[V] = \binom{m}{2}(n - k + 1)2^{-k}$ (`main.tex` line 752). -/
theorem integral_samePosCount {m n k : ℕ} (hkn : k ≤ n) :
    ∫ X, samePosCount k X ∂(sourceMeasure m n) =
      (Nat.choose m 2 : ℝ) * ((n - k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
  simp_rw [samePosCount_def, samePosIndicator_def, integral_finset_sum_sourceMeasure,
    integral_indicator_eq_sourceProb]
  have hinner : ∀ p ∈ samePosPairs m,
      ∑ a : Fin (n + 1 - k), sourceProb m n {X | kmerAt k (X p.1) a = kmerAt k (X p.2) a} =
        ((n - k + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k)⁻¹ := fun p hp ↦ by
    simp_rw [sourceProb_kmerAt_eq_of_ne (ne_of_lt (mem_samePosPairs.mp hp)), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show n + 1 - k = n - k + 1 by omega]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_samePosPairs, nsmul_eq_mul, mul_assoc]
/-- Exact probability $\frac{1}{4} 2^{-k}$ of an interior flanked same-position $k$-mer match. -/
theorem sourceProb_flanked_samePos_match {m n k : ℕ} {i j : Fin m} (hij : i ≠ j)
    (a : Fin (n + 1 - k)) (ha0 : 0 < a.val) (hak : a.val < n - k) :
    sourceProb m n {X | kmerAt k (X i) a = kmerAt k (X j) a ∧
      X i ⟨a.val - 1, by omega⟩ ≠ X j ⟨a.val - 1, by omega⟩ ∧
      X i ⟨a.val + k, by omega⟩ ≠ X j ⟨a.val + k, by omega⟩} =
      (1 / 4 : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
  simp only [kmerAt_eq_iff_forall_kmerSupport a a]
  rw [sourceProb_eq_and_two_ne hij (kmerSupport k a) (shiftIdx a a)
    ⟨a.val - 1, by omega⟩ ⟨a.val + k, by omega⟩
    (fun h ↦ by have hv := congr_arg Fin.val h; dsimp at hv; omega)
    (by rw [mem_kmerSupport]; dsimp; omega) (by rw [mem_kmerSupport]; dsimp; omega),
    card_kmerSupport]
/-- Exact first moment $\mathbb{E}[V^\circ] = \frac{1}{4}\binom{m}{2}(n - k - 1)2^{-k}$. -/
theorem integral_flankedSamePosCount {m n k : ℕ} (hkn : k + 1 ≤ n) :
    ∫ X, flankedSamePosCount k X ∂(sourceMeasure m n) =
      (1 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * ((n - k - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
  simp_rw [flankedSamePosCount_def, integral_finset_sum_sourceMeasure]
  have hinner : ∀ p ∈ samePosPairs m,
      (∑ a : Fin (n + 1 - k), ∫ X, flankedSamePosIndicator k p.1 p.2 a X ∂(sourceMeasure m n)) =
        (1 / 4 : ℝ) * ((n - k - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k)⁻¹ := fun p hp ↦ by
    have hsplit : (∑ a : Fin (n + 1 - k),
        ∫ X, flankedSamePosIndicator k p.1 p.2 a X ∂(sourceMeasure m n)) =
        ∑ a ∈ interiorWindows n k, ((1 / 4 : ℝ) * ((2 : ℝ) ^ k)⁻¹) := by
      rw [← Finset.sum_subset (Finset.subset_univ (interiorWindows n k))]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha' := mem_interiorWindows.mp ha
        simp only [flankedSamePosIndicator_def, ha', and_self, ↓reduceDIte,
          integral_indicator_eq_sourceProb]
        exact sourceProb_flanked_samePos_match (ne_of_lt (mem_samePosPairs.mp hp)) a ha'.1 ha'.2
      · intro a _ ha; simp [flankedSamePosIndicator_def,
          show ¬ (0 < a.val ∧ a.val < n - k) by simpa [mem_interiorWindows] using ha]
    rw [hsplit, Finset.sum_const, card_interiorWindows hkn, nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_samePosPairs, nsmul_eq_mul]; ring
/-- Disjoint row orientations for any two distinct ordered pairs in `samePosPairs m`. -/
theorem exists_disjoint_orientation_of_samePosPairs_ne {m : ℕ} {p q : Fin m × Fin m}
    (hp : p ∈ samePosPairs m) (hq : q ∈ samePosPairs m) (hne : p ≠ q) :
    ∃ (u₁ v₁ u₂ v₂ : Fin m),
      ((u₁ = p.1 ∧ v₁ = p.2) ∨ (u₁ = p.2 ∧ v₁ = p.1)) ∧
      ((u₂ = q.1 ∧ v₂ = q.2) ∨ (u₂ = q.2 ∧ v₂ = q.1)) ∧
      u₁ ≠ u₂ ∧ v₁ ≠ u₁ ∧ v₁ ≠ u₂ ∧ v₂ ≠ u₁ ∧ v₂ ≠ u₂ := by
  rcases p with ⟨i, j⟩; rcases q with ⟨s, t⟩
  have hij := mem_samePosPairs.mp hp; have hst := mem_samePosPairs.mp hq
  by_cases his : i = s
  · subst his; exact ⟨j, i, t, i, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
      fun h ↦ hne (Prod.ext rfl h), ne_of_lt hij, ne_of_lt hst, ne_of_lt hij, ne_of_lt hst⟩
  · by_cases hit : i = t
    · subst hit; exact ⟨j, i, s, i, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
        ne_of_gt (lt_trans hst hij), ne_of_lt hij, ne_of_gt hst, ne_of_lt hij, ne_of_gt hst⟩
    · by_cases hjs : j = s
      · subst hjs; exact ⟨i, j, t, j, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩,
          ne_of_lt (lt_trans hij hst), ne_of_gt hij, ne_of_lt hst, ne_of_gt hij, ne_of_lt hst⟩
      · exact ⟨i, j, s, t, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩,
          his, ne_of_gt hij, hjs, Ne.symm hit, ne_of_gt hst⟩
/-- At most $2k$ $b \in \mathrm{Fin}\ n'$ satisfy $a_0 < b + d + k \wedge b + d < a_0 + k$. -/
theorem card_filter_shift_overlap_le_two_mul (n' k a₀ d : ℕ) :
    (Finset.univ.filter fun b : Fin n' ↦ a₀ < b.val + d + k ∧ b.val + d < a₀ + k).card ≤
      2 * k := by
  by_cases hk : k = 0
  · subst hk
    rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by omega)]
  · let f : {b : Fin n' // a₀ < b.val + d + k ∧ b.val + d < a₀ + k} → Fin (2 * k) :=
      fun b ↦ ⟨b.1.val + d - (a₀ + 1 - k), by omega⟩
    have hinj : Function.Injective f := fun b₁ b₂ h ↦ by
      have hv := congr_arg Fin.val h; dsimp [f] at hv; have := b₁.2.1; have := b₂.2.1; ext; omega
    simpa [Fintype.card_subtype, Fintype.card_fin] using Fintype.card_le_of_injective f hinj
/-- At most $2k$ indices $b \in \mathrm{Fin}\ n'$ satisfy $a_0 < b + k \wedge b < a_0 + k$. -/
theorem card_filter_overlap_le_two_mul (n' k a₀ : ℕ) :
    (Finset.univ.filter fun b : Fin n' ↦ a₀ < b.val + k ∧ b.val < a₀ + k).card ≤ 2 * k := by
  simpa using card_filter_shift_overlap_le_two_mul n' k a₀ 0
private lemma sourceProb_two_samePos_eq_of_ne {m n k : ℕ} {p q : Fin m × Fin m}
    (hp : p ∈ samePosPairs m) (hq : q ∈ samePosPairs m) (hne : p ≠ q) (a b : Fin (n + 1 - k)) :
    sourceProb m n {X | kmerAt k (X p.1) a = kmerAt k (X p.2) a ∧
      kmerAt k (X q.1) b = kmerAt k (X q.2) b} ≤ ((2 : ℝ) ^ (2 * k))⁻¹ := by
  obtain ⟨u₁, v₁, u₂, v₂, hp_or, hq_or, hu₁₂, hv₁u₁, hv₁u₂, hv₂u₁, hv₂u₂⟩ :=
    exists_disjoint_orientation_of_samePosPairs_ne hp hq hne
  rw [← show (kmerSupport k a).card + (kmerSupport k b).card = 2 * k by
    rw [card_kmerSupport, card_kmerSupport, two_mul]]
  refine sourceProb_le_two_pow_of_two_row_constraints hu₁₂ hv₁u₁ hv₁u₂ hv₂u₁ hv₂u₂
    (kmerSupport k a) (kmerSupport k b) id id fun X ⟨h1, h2⟩ ↦ ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rcases hp_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact eq_on_kmerSupport_of_kmerAt_eq h1 hu; exact eq_on_kmerSupport_of_kmerAt_eq h1.symm hu]
  · rcases hq_or with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [exact eq_on_kmerSupport_of_kmerAt_eq h2 hu; exact eq_on_kmerSupport_of_kmerAt_eq h2.symm hu]
private lemma sourceProb_two_samePos_self_le_of_nonoverlap {m n k : ℕ} {i j : Fin m}
    (hij : i ≠ j) (a b : Fin (n + 1 - k)) (hno : ¬ (a.val < b.val + k ∧ b.val < a.val + k)) :
    sourceProb m n {X | kmerAt k (X i) a = kmerAt k (X j) a ∧
      kmerAt k (X i) b = kmerAt k (X j) b} ≤ ((2 : ℝ) ^ (2 * k))⁻¹ := by
  classical
  let S : Finset (Fin n) := kmerSupport k a ∪ kmerSupport k b
  rw [← show S.card = 2 * k by rw [Finset.card_union_of_disjoint
    (disjoint_kmerSupport_of_not_overlap hno), card_kmerSupport, card_kmerSupport, two_mul]]
  refine sourceProb_le_two_pow_of_single_row hij S id fun X ⟨h1, h2⟩ u hu ↦ ?_
  rcases Finset.mem_union.mp hu with huA | huB <;>
    [exact eq_on_kmerSupport_of_kmerAt_eq h1 huA; exact eq_on_kmerSupport_of_kmerAt_eq h2 huB]
/-- Second moment upper bound $\mathbb{E}[V^2] \le m^4 n^2 2^{-2k} + 2 m^2 n k 2^{-k}$
(`\label{eq:denominator}`, `main.tex` lines 769–772). -/
theorem integral_sq_samePosCount_le {m n k : ℕ} (hk : 1 ≤ k) :
    ∫ X, (samePosCount k X) ^ 2 ∂(sourceMeasure m n) ≤
      (m : ℝ) ^ 4 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * k))⁻¹ +
        2 * (m : ℝ) ^ 2 * (n : ℝ) * (k : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
  classical
  let Idx := (Fin m × Fin m) × Fin (n + 1 - k); let S : Finset Idx := samePosPairs m ×ˢ Finset.univ
  have hsum_eq : ∀ X : SeqEnsemble m n, (samePosCount k X) ^ 2 = ∑ q ∈ S ×ˢ S,
      samePosIndicator k q.1.1.1 q.1.1.2 q.1.2 X * samePosIndicator k q.2.1.1 q.2.1.2 q.2.2 X :=
    fun X ↦ by rw [show samePosCount k X = ∑ q ∈ S, samePosIndicator k q.1.1 q.1.2 q.2 X by
      rw [samePosCount_def, ← Finset.sum_product'], sq, Finset.sum_mul_sum, ← Finset.sum_product']
  simp_rw [hsum_eq]; rw [integral_finset_sum_sourceMeasure]
  let C : Idx × Idx → Prop := fun q ↦
    q.1.1 = q.2.1 ∧ (q.1.2.val < q.2.2.val + k ∧ q.2.2.val < q.1.2.val + k)
  have hterm : ∀ q : Idx × Idx,
      ∫ X, samePosIndicator k q.1.1.1 q.1.1.2 q.1.2 X *
          samePosIndicator k q.2.1.1 q.2.1.2 q.2.2 X ∂(sourceMeasure m n) =
        sourceProb m n {X | kmerAt k (X q.1.1.1) q.1.2 = kmerAt k (X q.1.1.2) q.1.2 ∧
          kmerAt k (X q.2.1.1) q.2.2 = kmerAt k (X q.2.1.2) q.2.2} := fun q ↦ by
    have hprod : ∀ X : SeqEnsemble m n, samePosIndicator k q.1.1.1 q.1.1.2 q.1.2 X *
        samePosIndicator k q.2.1.1 q.2.1.2 q.2.2 X = if kmerAt k (X q.1.1.1) q.1.2 =
          kmerAt k (X q.1.1.2) q.1.2 ∧ kmerAt k (X q.2.1.1) q.2.2 = kmerAt k (X q.2.1.2) q.2.2
          then 1 else 0 := fun X ↦ by simp only [samePosIndicator_def]; split_ifs <;> simp_all
    simp_rw [hprod]; exact integral_indicator_eq_sourceProb _
  simp_rw [hterm]
  have hScard : S.card ≤ m ^ 2 * n := by
    have h1 : (samePosPairs m).card ≤ m ^ 2 := by
      simpa [Fintype.card_prod, Fintype.card_fin, sq] using Finset.card_le_univ (samePosPairs m)
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; exact Nat.mul_le_mul h1 (by omega)
  rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) C, add_comm]; refine add_le_add ?_ ?_
  · have hbound1 : ∀ q ∈ (S ×ˢ S).filter (fun q ↦ ¬ C q),
        sourceProb m n {X | kmerAt k (X q.1.1.1) q.1.2 = kmerAt k (X q.1.1.2) q.1.2 ∧
          kmerAt k (X q.2.1.1) q.2.2 = kmerAt k (X q.2.1.2) q.2.2} ≤ ((2 : ℝ) ^ (2 * k))⁻¹ := by
      intro q hq; rcases Finset.mem_filter.mp hq with ⟨hqS, hnotC⟩
      rcases Finset.mem_product.mp hqS with ⟨hq1, hq2⟩
      have hp1 := (Finset.mem_product.mp hq1).1; have hp2 := (Finset.mem_product.mp hq2).1
      by_cases hpq : q.1.1 = q.2.1
      · rw [← hpq]; exact sourceProb_two_samePos_self_le_of_nonoverlap
          (ne_of_lt (mem_samePosPairs.mp hp1)) q.1.2 q.2.2 (fun h ↦ hnotC ⟨hpq, h⟩)
      · exact sourceProb_two_samePos_eq_of_ne hp1 hp2 hpq q.1.2 q.2.2
    refine (Finset.sum_le_sum hbound1).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    exact_mod_cast (Finset.card_filter_le _ _).trans
      (by rw [Finset.card_product]; exact (Nat.mul_le_mul hScard hScard).trans_eq (by ring))
  · have hbound2 : ∀ q ∈ (S ×ˢ S).filter C,
        sourceProb m n {X | kmerAt k (X q.1.1.1) q.1.2 = kmerAt k (X q.1.1.2) q.1.2 ∧
          kmerAt k (X q.2.1.1) q.2.2 = kmerAt k (X q.2.1.2) q.2.2} ≤ ((2 : ℝ) ^ k)⁻¹ := by
      intro q hq; rcases Finset.mem_filter.mp hq with ⟨hqS, _⟩
      have hp1 := (Finset.mem_product.mp (Finset.mem_product.mp hqS).1).1
      exact (sourceProb_mono fun _ h ↦ And.left h).trans
        (sourceProb_kmerAt_eq_of_ne (ne_of_lt (mem_samePosPairs.mp hp1)) q.1.2 q.1.2).le
    refine (Finset.sum_le_sum hbound2).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]; gcongr
    let T := S.biUnion fun q₁ ↦ (Finset.univ.filter fun b : Fin (n + 1 - k) ↦
      q₁.2.val < b.val + k ∧ b.val < q₁.2.val + k).image fun b ↦ (q₁, (q₁.1, b))
    have hsub : (S ×ˢ S).filter C ⊆ T := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqS, hpeq, hov⟩
      exact Finset.mem_biUnion.mpr ⟨q.1, (Finset.mem_product.mp hqS).1, Finset.mem_image.mpr
        ⟨q.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hov⟩, by ext <;> simp [hpeq]⟩⟩
    exact_mod_cast calc ((S ×ˢ S).filter C).card ≤ T.card := Finset.card_le_card hsub
      _ ≤ ∑ q₁ ∈ S, (2 * k) := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q₁ _ ↦
          Finset.card_image_le.trans (card_filter_overlap_le_two_mul (n + 1 - k) k q₁.2.val))
      _ ≤ 2 * m ^ 2 * n * k := by
          rw [Finset.sum_const, smul_eq_mul]
          exact (Nat.mul_le_mul_right (2 * k) hScard).trans_eq (by ring)
/-- Second moment upper bound for `flankedSamePosCount` ($V^\circ \le V$). -/
theorem integral_sq_flankedSamePosCount_le {m n k : ℕ} (hk : 1 ≤ k) :
    ∫ X, (flankedSamePosCount k X) ^ 2 ∂(sourceMeasure m n) ≤
      (m : ℝ) ^ 4 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * k))⁻¹ +
        2 * (m : ℝ) ^ 2 * (n : ℝ) * (k : ℝ) * ((2 : ℝ) ^ k)⁻¹ :=
  (integral_mono_sourceMeasure fun X ↦ pow_le_pow_left₀ (flankedSamePosCount_nonneg X)
    (flankedSamePosCount_le_samePosCount X) 2).trans (integral_sq_samePosCount_le hk)
/-- Positivity of $\mathbb{E}[V^2]$ whenever $\mathbb{E}[V] > 0$. -/
theorem integral_sq_pos_of_integral_pos {m n : ℕ} {V : SeqEnsemble m n → ℝ}
    (hpos : 0 < ∫ X, V X ∂(sourceMeasure m n)) : 0 < ∫ X, (V X) ^ 2 ∂(sourceMeasure m n) := by
  by_contra hle; push Not at hle
  have heq0 : ∫ X, (V X) ^ 2 ∂(sourceMeasure m n) = 0 :=
    le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [integral_sourceMeasure] at heq0 hpos
  have hsum0 := (div_eq_zero_iff.mp heq0).resolve_right (by positivity)
  have hall0 : ∀ X : SeqEnsemble m n, V X = 0 := fun X ↦ sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 X (Finset.mem_univ X))
  simp [hall0] at hpos
/-- Paley–Zygmund lower bound on `sourceProb m n (errorEvent m n k)` from moment bounds on $V$. -/
theorem sourceProb_errorEvent_ge_of_moments {m n k : ℕ} (V : SeqEnsemble m n → ℝ)
    (hsub : {X | 0 < V X} ⊆ errorEvent m n k) {c₁ c₂ M : ℝ} (hc₁ : 0 < c₁) (hM : 0 < M)
    (h1 : c₁ * M ≤ ∫ X, V X ∂(sourceMeasure m n))
    (h2 : ∫ X, (V X) ^ 2 ∂(sourceMeasure m n) ≤ c₂ * M ^ 2) :
    c₁ ^ 2 / c₂ ≤ sourceProb m n (errorEvent m n k) := by
  have hpos : 0 < ∫ X, V X ∂(sourceMeasure m n) := lt_of_lt_of_le (by positivity) h1
  calc c₁ ^ 2 / c₂ = (c₁ * M) ^ 2 / (c₂ * M ^ 2) := by
        rw [mul_pow, mul_div_mul_right _ _ (by positivity)]
    _ ≤ (∫ X, V X ∂(sourceMeasure m n)) ^ 2 / (∫ X, (V X) ^ 2 ∂(sourceMeasure m n)) :=
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) h1 2)
          (integral_sq_pos_of_integral_pos hpos) h2
    _ ≤ sourceProb m n {X | 0 < V X} := sourceProb_pos_ge_sq_integral_div V hpos
    _ ≤ sourceProb m n (errorEvent m n k) := sourceProb_mono hsub
/-- **First Converse Regime** (`main.tex` lines 741–782): If $\alpha > 0$, $\beta > 0$, and
$\beta < 2\alpha + 1$, then $(\alpha, \beta) \notin \mathcal{F}$. -/
theorem not_isFeasiblePair_of_lt_two_mul_add_one {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ : β < 2 * α + 1) : ¬ IsFeasiblePair α β := by
  rw [isFeasiblePair_iff]; rintro ⟨_, _, hrec⟩
  have herr := (tendsto_reconstructs_one_iff_tendsto_errorEvent_zero α β).mp hrec
  have hev_dom := eventually_mul_kSeq_pow_two_pow_le (C := 2) hα hβ0 1 1 1 (by simpa using hβ)
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      (1 / 32 : ℝ) ^ 2 / 2 ≤ sourceProb (mSeq α n) n (errorEvent (mSeq α n) n (kSeq β n)) := by
    filter_upwards [eventually_two_le_mSeq_and_half_rpow_le hα,
      eventually_two_le_kSeq_and_lt hβ0, eventually_mul_kSeq_add_two_le hβ0 2,
      hev_dom] with n ⟨hm2, _⟩ ⟨hk2, _⟩ hkn2 hdom
    let m := mSeq α n; let k := kSeq β n; have hkn1 : k + 1 ≤ n := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hchoose := quarter_mul_sq_le_choose_two hm2
    have hnk : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n - k - 1 : ℕ) : ℝ) := by
      have hc : (n : ℝ) ≤ ((2 * (n - k - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ _)
      push_cast at hc; linarith
    let M : ℝ := (m : ℝ) ^ 2 * (n : ℝ) * ((2 : ℝ) ^ k)⁻¹
    have hEV_ge : (1 / 32 : ℝ) * M ≤ ∫ X, flankedSamePosCount k X ∂(sourceMeasure m n) := by
      rw [integral_flankedSamePosCount hkn1]
      calc (1 / 32 : ℝ) * M = (1 / 4 : ℝ) * ((1 / 4 : ℝ) * (m : ℝ) ^ 2) * ((1 / 2 : ℝ) * (n : ℝ)) *
            ((2 : ℝ) ^ k)⁻¹ := by dsimp [M]; ring
        _ ≤ (1 / 4 : ℝ) * (Nat.choose m 2 : ℝ) * ((n - k - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
            gcongr
    have hEV2_le : ∫ X, (flankedSamePosCount k X) ^ 2 ∂(sourceMeasure m n) ≤ 2 * M ^ 2 := by
      have h1 := integral_sq_flankedSamePosCount_le (m := m) (n := n) (k := k) (by omega)
      have h2 := mul_pow_two_pow_inv_le (c := 1) (d := 1) hdom
      have hM2 : M ^ 2 = (m : ℝ) ^ 4 * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * k))⁻¹ := by
        dsimp [M]; rw [two_mul, pow_add, mul_inv]; ring
      norm_num at h2; linarith
    exact sourceProb_errorEvent_ge_of_moments (flankedSamePosCount k)
      (setOf_flankedSamePosCount_pos_subset_errorEvent m n k) (by norm_num) (by positivity)
      hEV_ge hEV2_le
  have hev_lt := herr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < (1 / 32 : ℝ) ^ 2 / 2))
  rcases (hev_lb.and hev_lt).exists with ⟨n, hge, hlt⟩; linarith

end Papers.arxiv_2305_05820
