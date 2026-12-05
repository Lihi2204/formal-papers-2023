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

public import Papers.arxiv_2305_05820.OverlapRepeat

/-!
# Section IV.A & Appendix B — Multiplicity Bounds and Lemma 2

This module formalizes node/edge traversal multiplicity bounds and Lemma 2 from Section IV.A
(`main.tex` lines 563–575) and Appendix B (`main.tex` lines 926–933) of Kel Levick and Ilan
Shomorony, *Fundamental Limits of Multiple Sequence Reconstruction from Substrings*
(`arXiv:2305.05820v1`):

1. **Multiplicity bounds under $\bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}}$**:
   - `seqNodeMult_le_one_of_not_eventA`, `seqEdgeMult_le_one_of_not_eventA`: under
     $\mathcal{X} \notin \mathcal{A}$, every sequence visits each $k$-mer node and traverses each
     $(k+1)$-mer edge at most once.
   - `nodeMultiplicity_le_two_of_not_eventA_not_eventB_not_eventC` and
     `edgeMultiplicity_le_two_of_not_eventA_not_eventB_not_eventC` (`main.tex` line 566 &
     Appendix B line 932): for $2 \le k \le n$ and
     $\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup \mathcal{C}$, every $k$-mer node and
     $(k+1)$-mer edge has multiplicity at most $2$ in $\mathcal{X}$.
2. **Lemma 2 (`\label{lm:fulldet}`, `main.tex` line 571 & Appendix B lines 930–933)**:
   - `lemma_fulldet` and `lemma_fulldet_edge`: for $2 \le k < n$, if
     $\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup \mathcal{C}$ and
     $\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$, then every node $\mathbf{v}$
     and every edge $e$ has the same multiplicity in $\tilde{\mathcal{X}}$ as in $\mathcal{X}$:
     $\mu_{\tilde{\mathcal{X}}}(\mathbf{v}) = \mu_{\mathcal{X}}(\mathbf{v})$ and
     $\mu_{\tilde{\mathcal{X}}}(e) = \mu_{\mathcal{X}}(e)$.

## Main declarations

- `Papers.arxiv_2305_05820.seqNodeMult_le_one_of_not_eventA`,
  `Papers.arxiv_2305_05820.seqEdgeMult_le_one_of_not_eventA`
- `Papers.arxiv_2305_05820.nodeMultiplicity_eq_card_filter`,
  `Papers.arxiv_2305_05820.edgeMultiplicity_eq_card_filter`,
  `Papers.arxiv_2305_05820.pos_and_lt_of_kmerAt_eq_of_not_eventC`
- `Papers.arxiv_2305_05820.nodeMultiplicity_le_two_of_not_eventA_not_eventB_not_eventC`,
  `Papers.arxiv_2305_05820.edgeMultiplicity_le_two_of_not_eventA_not_eventB_not_eventC`
- `Papers.arxiv_2305_05820.end_kmerAt_exists_of_spectrum_eq`,
  `Papers.arxiv_2305_05820.start_kmerAt_exists_of_spectrum_eq`
- `Papers.arxiv_2305_05820.nodeMultiplicity_le_of_spectrum_eq`,
  `Papers.arxiv_2305_05820.lemma_fulldet`,
  `Papers.arxiv_2305_05820.lemma_fulldet_edge`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.05820v1`):
- Section IV.A (lines 563–575): multiplicity bound $\mu_{\mathcal{X}}(\mathbf{v}) \le 2$ and
  Lemma 2, formalized in the asymptotic non-trivial substring regime $2 \le k < n$.
- Appendix B (lines 926–933): proof of Lemma 2.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_05820

/-! ### 1. Multiplicity bounds under $\bar{\mathcal{A}}, \bar{\mathcal{B}}, \bar{\mathcal{C}}$ -/

/-- Under `X ∉ eventA m n k`, every sequence `X i` contains each $k$-mer `v` at most once. -/
theorem seqNodeMult_le_one_of_not_eventA {m n k : ℕ} {X : SeqEnsemble m n}
    (hA : X ∉ eventA m n k) (i : Fin m) (v : Seq k) :
    seqNodeMult k (X i) v ≤ 1 := by
  rw [seqNodeMult_def, Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_contra hab
  exact hA (mem_eventA.mpr ⟨i, a, b, hab, ha.trans hb.symm⟩)

/-- Under `X ∉ eventA m n k`, every sequence `X i` traverses each $(k+1)$-mer `e` at most once. -/
theorem seqEdgeMult_le_one_of_not_eventA {m n k : ℕ} {X : SeqEnsemble m n}
    (hA : X ∉ eventA m n k) (i : Fin m) (e : Seq (k + 1)) :
    seqEdgeMult k (X i) e ≤ 1 := by
  rw [seqEdgeMult_def, Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  by_contra hab
  have hinit := congr_arg Fin.init (ha.trans hb.symm)
  simp only [init_kp1merAt] at hinit
  have hne : (⟨a.val, by omega⟩ : Fin (n + 1 - k)) ≠ ⟨b.val, by omega⟩ := by
    intro h
    apply hab
    ext
    simpa using congr_arg Fin.val h
  exact hA (mem_eventA.mpr ⟨i, ⟨a.val, by omega⟩, ⟨b.val, by omega⟩, hne, hinit⟩)

/-- Characterization of `nodeMultiplicity k X v` as the cardinality of the set of pairs
`(i, a) : Fin m × Fin (n + 1 - k)` with `kmerAt k (X i) a = v`. -/
theorem nodeMultiplicity_eq_card_filter {m n k : ℕ} (X : SeqEnsemble m n) (v : Seq k) :
    nodeMultiplicity k X v =
      (Finset.univ.filter fun p : Fin m × Fin (n + 1 - k) ↦ kmerAt k (X p.1) p.2 = v).card := by
  rw [nodeMultiplicity_def]
  simp only [seqNodeMult_def, Finset.card_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-- Characterization of `edgeMultiplicity k X e` as the cardinality of the set of pairs
`(i, a) : Fin m × Fin (n - k)` with `kp1merAt k (X i) a = e`. -/
theorem edgeMultiplicity_eq_card_filter {m n k : ℕ} (X : SeqEnsemble m n) (e : Seq (k + 1)) :
    edgeMultiplicity k X e =
      (Finset.univ.filter fun p : Fin m × Fin (n - k) ↦ kp1merAt k (X p.1) p.2 = e).card := by
  rw [edgeMultiplicity_def]
  simp only [seqEdgeMult_def, Finset.card_filter]
  rw [← Finset.univ_product_univ, Finset.sum_product]

/-- Under `X ∉ eventC m n k`, any $k$-mer match `kmerAt k (X i) a = kmerAt k (X j) b` between
distinct positions `(i, a) ≠ (j, b)` occurs at an internal position `1 ≤ a.val ∧ a.val < n - k`. -/
theorem pos_and_lt_of_kmerAt_eq_of_not_eventC {m n k : ℕ} (hkn : k ≤ n) {X : SeqEnsemble m n}
    (hC : X ∉ eventC m n k) {i j : Fin m} {a b : Fin (n + 1 - k)}
    (hne : (i, a) ≠ (j, b)) (heq : kmerAt k (X i) a = kmerAt k (X j) b) :
    1 ≤ a.val ∧ a.val < n - k := by
  have hcond : a ≠ b ∨ i ≠ j := by
    by_contra h
    push Not at h
    exact hne (Prod.ext h.2 h.1)
  constructor
  · by_contra ha0
    have ha_eq : a = ⟨0, by omega⟩ := by ext; dsimp; omega
    rw [ha_eq] at heq hcond
    exact hC (mem_eventC.mpr (Or.inl ⟨hkn, i, j, b, hcond, heq⟩))
  · by_contra han
    have ha_eq : a = ⟨n - k, by omega⟩ := by ext; dsimp; omega
    rw [ha_eq] at heq hcond
    exact hC (mem_eventC.mpr (Or.inr ⟨hkn, i, j, b, hcond, heq⟩))

private lemma kmerAt_prev_eq_of_eq_of_zero_eq {n k : ℕ} (hk : 1 ≤ k) {x y : Seq n}
    {a c : Fin (n + 1 - k)} (ha : 1 ≤ a.val) (hc : 1 ≤ c.val)
    (heq : kmerAt k x a = kmerAt k y c)
    (h0 : kmerAt k x ⟨a.val - 1, by omega⟩ ⟨0, hk⟩ = kmerAt k y ⟨c.val - 1, by omega⟩ ⟨0, hk⟩) :
    kmerAt k x ⟨a.val - 1, by omega⟩ = kmerAt k y ⟨c.val - 1, by omega⟩ := by
  ext ⟨r, hr⟩
  rcases r with _ | r
  · exact h0
  · have hstep := congr_fun heq ⟨r, by omega⟩
    simp only [kmerAt_apply] at hstep ⊢
    have h1 : a.val - 1 + (r + 1) = a.val + r := by omega
    have h2 : c.val - 1 + (r + 1) = c.val + r := by omega
    simpa [h1, h2] using hstep

private lemma mem_eventB_of_three_kmerAt_eq_of_prev_bit_eq {m n k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ n) {X : SeqEnsemble m n} (hC : X ∉ eventC m n k)
    {i₁ i₂ i₃ : Fin m} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {a₁ a₂ a₃ : Fin (n + 1 - k)}
    (heq12 : kmerAt k (X i₁) a₁ = kmerAt k (X i₂) a₂)
    (heq13 : kmerAt k (X i₁) a₁ = kmerAt k (X i₃) a₃)
    (hbit : X i₁ ⟨a₁.val - 1, by omega⟩ = X i₂ ⟨a₂.val - 1, by omega⟩) :
    X ∈ eventB m n k := by
  have ha1 := (pos_and_lt_of_kmerAt_eq_of_not_eventC hkn hC
    (fun h ↦ h12 (congr_arg Prod.fst h)) heq12).1
  have ha2 := (pos_and_lt_of_kmerAt_eq_of_not_eventC hkn hC
    (fun h ↦ h12.symm (congr_arg Prod.fst h)) heq12.symm).1
  have hprev : kmerAt k (X i₁) ⟨a₁.val - 1, by omega⟩ =
      kmerAt k (X i₂) ⟨a₂.val - 1, by omega⟩ := by
    refine kmerAt_prev_eq_of_eq_of_zero_eq (by omega) ha1 ha2 heq12 ?_
    simpa using hbit
  exact mem_eventB.mpr ⟨i₁, i₂, i₃, ⟨a₁.val - 1, by omega⟩, a₁, ⟨a₂.val - 1, by omega⟩, a₃,
    h12, h13, hprev, heq13, by dsimp; omega, by dsimp; omega, Or.inl h23⟩

/-- Under `2 ≤ k ≤ n` and `X ∉ eventA m n k ∪ eventB m n k ∪ eventC m n k`, every $k$-mer node
`v : Seq k` has multiplicity at most `2` in `X` (`main.tex` line 566 & Appendix B line 932). -/
theorem nodeMultiplicity_le_two_of_not_eventA_not_eventB_not_eventC {m n k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ n) {X : SeqEnsemble m n} (hA : X ∉ eventA m n k)
    (hB : X ∉ eventB m n k) (hC : X ∉ eventC m n k) (v : Seq k) :
    nodeMultiplicity k X v ≤ 2 := by
  rw [nodeMultiplicity_eq_card_filter]
  by_contra hgt
  have hlt : 2 < (Finset.univ.filter fun p : Fin m × Fin (n + 1 - k) ↦
      kmerAt k (X p.1) p.2 = v).card := by omega
  rw [Finset.two_lt_card] at hlt
  rcases hlt with ⟨⟨i₁, a₁⟩, hp₁, ⟨i₂, a₂⟩, hp₂, ⟨i₃, a₃⟩, hp₃, hne12, hne13, hne23⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂ hp₃
  have hi12 : i₁ ≠ i₂ := by
    intro h
    subst h
    exact hne12 (Prod.ext rfl (by
      by_contra hab
      exact hA (mem_eventA.mpr ⟨i₁, a₁, a₂, hab, hp₁.trans hp₂.symm⟩)))
  have hi13 : i₁ ≠ i₃ := by
    intro h
    subst h
    exact hne13 (Prod.ext rfl (by
      by_contra hab
      exact hA (mem_eventA.mpr ⟨i₁, a₁, a₃, hab, hp₁.trans hp₃.symm⟩)))
  have hi23 : i₂ ≠ i₃ := by
    intro h
    subst h
    exact hne23 (Prod.ext rfl (by
      by_contra hab
      exact hA (mem_eventA.mpr ⟨i₂, a₂, a₃, hab, hp₂.trans hp₃.symm⟩)))
  have hbool : ∀ x y z : Bool, x = y ∨ x = z ∨ y = z := by decide
  rcases hbool (X i₁ ⟨a₁.val - 1, by omega⟩) (X i₂ ⟨a₂.val - 1, by omega⟩)
      (X i₃ ⟨a₃.val - 1, by omega⟩) with h12 | h13 | h23
  · exact hB (mem_eventB_of_three_kmerAt_eq_of_prev_bit_eq hk2 hkn hC hi12 hi13 hi23
      (hp₁.trans hp₂.symm) (hp₁.trans hp₃.symm) h12)
  · exact hB (mem_eventB_of_three_kmerAt_eq_of_prev_bit_eq hk2 hkn hC hi13 hi12 hi23.symm
      (hp₁.trans hp₃.symm) (hp₁.trans hp₂.symm) h13)
  · exact hB (mem_eventB_of_three_kmerAt_eq_of_prev_bit_eq hk2 hkn hC hi23 hi12.symm hi13.symm
      (hp₂.trans hp₃.symm) (hp₂.trans hp₁.symm) h23)

/-- For any sequence `x : Seq n` and edge `e : Seq (k + 1)`,
`seqEdgeMult k x e ≤ seqNodeMult k x (Fin.init e)`. -/
theorem seqEdgeMult_le_seqNodeMult_init {n k : ℕ} (x : Seq n) (e : Seq (k + 1)) :
    seqEdgeMult k x e ≤ seqNodeMult k x (Fin.init e) := by
  rw [seqEdgeMult_def, seqNodeMult_def]
  let f : Fin (n - k) → Fin (n + 1 - k) := fun a ↦ ⟨a.val, by omega⟩
  refine Finset.card_le_card_of_injOn f (fun a ha ↦ ?_) (fun a₁ _ a₂ _ h ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [← ha, ← init_kp1merAt]
  · ext
    simpa [f] using congr_arg Fin.val h

/-- For any ensemble `X` and edge `e`,
`edgeMultiplicity k X e ≤ nodeMultiplicity k X (Fin.init e)`. -/
theorem edgeMultiplicity_le_nodeMultiplicity_init {m n k : ℕ} (X : SeqEnsemble m n)
    (e : Seq (k + 1)) :
    edgeMultiplicity k X e ≤ nodeMultiplicity k X (Fin.init e) := by
  rw [edgeMultiplicity_def, nodeMultiplicity_def]
  exact Finset.sum_le_sum fun i _ ↦ seqEdgeMult_le_seqNodeMult_init (X i) e

/-- Under `2 ≤ k ≤ n` and `X ∉ eventA m n k ∪ eventB m n k ∪ eventC m n k`, every $(k+1)$-mer edge
`e : Seq (k + 1)` has multiplicity at most `2` in `X`. -/
theorem edgeMultiplicity_le_two_of_not_eventA_not_eventB_not_eventC {m n k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k ≤ n) {X : SeqEnsemble m n} (hA : X ∉ eventA m n k)
    (hB : X ∉ eventB m n k) (hC : X ∉ eventC m n k) (e : Seq (k + 1)) :
    edgeMultiplicity k X e ≤ 2 :=
  (edgeMultiplicity_le_nodeMultiplicity_init X e).trans
    (nodeMultiplicity_le_two_of_not_eventA_not_eventB_not_eventC hk2 hkn hA hB hC (Fin.init e))

/-! ### 2. Lemma 2: uniqueness of node and edge multiplicities -/

/-- Total node multiplicity across all $v \in \{0,1\}^k$ in a single sequence `x : Seq n` is
`n + 1 - k`. -/
theorem sum_seqNodeMult {n k : ℕ} (x : Seq n) :
    ∑ v : Seq k, seqNodeMult k x v = n + 1 - k := by
  simp only [seqNodeMult_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Total node multiplicity across all $v \in \{0,1\}^k$ in an ensemble `X : SeqEnsemble m n` is
`m * (n + 1 - k)`. -/
theorem sum_nodeMultiplicity {m n k : ℕ} (X : SeqEnsemble m n) :
    ∑ v : Seq k, nodeMultiplicity k X v = m * (n + 1 - k) := by
  simp only [nodeMultiplicity_def]
  rw [Finset.sum_comm]
  simp [sum_seqNodeMult]

/-- Total edge multiplicity across all $e \in \{0,1\}^{k+1}$ in a single sequence `x : Seq n` is
`n - k`. -/
theorem sum_seqEdgeMult {n k : ℕ} (x : Seq n) :
    ∑ e : Seq (k + 1), seqEdgeMult k x e = n - k := by
  simp only [seqEdgeMult_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Total edge multiplicity across all $e \in \{0,1\}^{k+1}$ in an ensemble `X : SeqEnsemble m n` is
`m * (n - k)`. -/
theorem sum_edgeMultiplicity {m n k : ℕ} (X : SeqEnsemble m n) :
    ∑ e : Seq (k + 1), edgeMultiplicity k X e = m * (n - k) := by
  simp only [edgeMultiplicity_def]
  rw [Finset.sum_comm]
  simp [sum_seqEdgeMult]

/-- Under `X ∉ eventC m n k`, no edge `e ∈ spectrum k X` has `Fin.init e` equal to any end $k$-mer
`kmerAt k (X i) ⟨n - k, _⟩` (`main.tex` line 616 & Appendix B line 931). -/
theorem not_mem_spectrum_of_init_eq_end {m n k : ℕ} (hkn : k ≤ n) {X : SeqEnsemble m n}
    (hC : X ∉ eventC m n k) (i : Fin m) {e : Seq (k + 1)}
    (hinit : Fin.init e = kmerAt k (X i) ⟨n - k, by omega⟩) :
    e ∉ spectrum k X := by
  rw [mem_spectrum]
  rintro ⟨j, a, rfl⟩
  rw [init_kp1merAt] at hinit
  have hne : (⟨n - k, by omega⟩ : Fin (n + 1 - k)) ≠ ⟨a.val, by omega⟩ := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp at hv
    omega
  exact hC (mem_eventC.mpr (Or.inr ⟨hkn, i, j, ⟨a.val, by omega⟩, Or.inl hne, hinit.symm⟩))

/-- Under `X ∉ eventC m n k`, no edge `e ∈ spectrum k X` has `Fin.tail e` equal to any start $k$-mer
`kmerAt k (X i) ⟨0, _⟩` (`main.tex` line 616 & Appendix B line 931). -/
theorem not_mem_spectrum_of_tail_eq_start {m n k : ℕ} (hkn : k ≤ n) {X : SeqEnsemble m n}
    (hC : X ∉ eventC m n k) (i : Fin m) {e : Seq (k + 1)}
    (htail : Fin.tail e = kmerAt k (X i) ⟨0, by omega⟩) :
    e ∉ spectrum k X := by
  rw [mem_spectrum]
  rintro ⟨j, a, rfl⟩
  rw [tail_kp1merAt] at htail
  have hne : (⟨0, by omega⟩ : Fin (n + 1 - k)) ≠ ⟨a.val + 1, by omega⟩ := by
    intro h
    have hv := congr_arg Fin.val h
    dsimp at hv
    omega
  exact hC (mem_eventC.mpr (Or.inl ⟨hkn, i, j, ⟨a.val + 1, by omega⟩, Or.inl hne, htail.symm⟩))

/-- Under `X ∉ eventC m n k` and `k < n`, for any `X'` with `spectrum k X' = spectrum k X`, the
set of end $k$-mers `{kmerAt k (X' r) ⟨n - k, _⟩ | r}` equals `{kmerAt k (X i) ⟨n - k, _⟩ | i}`. -/
theorem end_kmerAt_exists_of_spectrum_eq {m n k : ℕ} (hkn : k < n) {X X' : SeqEnsemble m n}
    (hC : X ∉ eventC m n k) (hspec : spectrum k X' = spectrum k X) (r : Fin m) :
    ∃ i : Fin m, kmerAt k (X' r) ⟨n - k, by omega⟩ = kmerAt k (X i) ⟨n - k, by omega⟩ := by
  have hex : ∀ i : Fin m, ∃ r' : Fin m,
      kmerAt k (X i) ⟨n - k, by omega⟩ = kmerAt k (X' r') ⟨n - k, by omega⟩ := by
    intro i
    have hmem : kp1merAt k (X i) ⟨n - k - 1, by omega⟩ ∈ spectrum k X' := by
      rw [hspec, mem_spectrum]
      exact ⟨i, ⟨n - k - 1, by omega⟩, rfl⟩
    rw [mem_spectrum] at hmem
    rcases hmem with ⟨r', b, he⟩
    have hb : b.val = n - k - 1 := by
      by_contra hne
      have hlt : b.val + 1 < n - k := by omega
      have hmem2 : kp1merAt k (X' r') ⟨b.val + 1, hlt⟩ ∈ spectrum k X := by
        rw [← hspec, mem_spectrum]
        exact ⟨r', ⟨b.val + 1, hlt⟩, rfl⟩
      have hinit2 : Fin.init (kp1merAt k (X' r') ⟨b.val + 1, hlt⟩) =
          kmerAt k (X i) ⟨n - k, by omega⟩ := by
        rw [init_kp1merAt]
        have htail := congr_arg Fin.tail he
        simp only [tail_kp1merAt] at htail
        refine htail.trans ?_
        congr 2
        omega
      exact not_mem_spectrum_of_init_eq_end (by omega) hC i hinit2 hmem2
    have htail := congr_arg Fin.tail he
    simp only [tail_kp1merAt] at htail
    refine ⟨r', ?_⟩
    refine (?_ : kmerAt k (X i) ⟨n - k, by omega⟩ =
      kmerAt k (X i) ⟨n - k - 1 + 1, by omega⟩).trans (htail.symm.trans ?_)
    · congr 2; omega
    · congr 2; omega
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i₁ i₂ hfi
    by_contra hne
    have heq : kmerAt k (X i₁) ⟨n - k, by omega⟩ = kmerAt k (X i₂) ⟨n - k, by omega⟩ := by
      rw [hf i₁, hf i₂, hfi]
    exact hC (mem_eventC.mpr (Or.inr ⟨by omega, i₁, i₂, ⟨n - k, by omega⟩, Or.inr hne, heq⟩))
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  rcases hsurj r with ⟨i, rfl⟩
  exact ⟨i, (hf i).symm⟩

/-- Symmetrically, under `X ∉ eventC m n k` and `k < n`, for any `X'` with
`spectrum k X' = spectrum k X`, every start $k$-mer `kmerAt k (X' r) ⟨0, _⟩` equals
`kmerAt k (X i) ⟨0, _⟩` for some `i : Fin m`. -/
theorem start_kmerAt_exists_of_spectrum_eq {m n k : ℕ} (hkn : k < n) {X X' : SeqEnsemble m n}
    (hC : X ∉ eventC m n k) (hspec : spectrum k X' = spectrum k X) (r : Fin m) :
    ∃ i : Fin m, kmerAt k (X' r) ⟨0, by omega⟩ = kmerAt k (X i) ⟨0, by omega⟩ := by
  have hex : ∀ i : Fin m, ∃ r' : Fin m,
      kmerAt k (X i) ⟨0, by omega⟩ = kmerAt k (X' r') ⟨0, by omega⟩ := by
    intro i
    have hmem : kp1merAt k (X i) ⟨0, by omega⟩ ∈ spectrum k X' := by
      rw [hspec, mem_spectrum]
      exact ⟨i, ⟨0, by omega⟩, rfl⟩
    rw [mem_spectrum] at hmem
    rcases hmem with ⟨r', b, he⟩
    have hb : b.val = 0 := by
      by_contra hne
      have hmem2 : kp1merAt k (X' r') ⟨b.val - 1, by omega⟩ ∈ spectrum k X := by
        rw [← hspec, mem_spectrum]
        exact ⟨r', ⟨b.val - 1, by omega⟩, rfl⟩
      have htail2 : Fin.tail (kp1merAt k (X' r') ⟨b.val - 1, by omega⟩) =
          kmerAt k (X i) ⟨0, by omega⟩ := by
        rw [tail_kp1merAt]
        have hinit := congr_arg Fin.init he
        simp only [init_kp1merAt] at hinit
        refine (?_ : kmerAt k (X' r') ⟨b.val - 1 + 1, by omega⟩ =
          kmerAt k (X' r') ⟨b.val, by omega⟩).trans hinit
        congr 2
        omega
      exact not_mem_spectrum_of_tail_eq_start (by omega) hC i htail2 hmem2
    have hinit := congr_arg Fin.init he
    simp only [init_kp1merAt] at hinit
    refine ⟨r', hinit.symm.trans ?_⟩
    congr 2
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i₁ i₂ hfi
    by_contra hne
    have heq : kmerAt k (X i₁) ⟨0, by omega⟩ = kmerAt k (X i₂) ⟨0, by omega⟩ := by
      rw [hf i₁, hf i₂, hfi]
    exact hC (mem_eventC.mpr (Or.inl ⟨by omega, i₁, i₂, ⟨0, by omega⟩, Or.inr hne, heq⟩))
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  rcases hsurj r with ⟨i, rfl⟩
  exact ⟨i, (hf i).symm⟩

private lemma two_le_card_filter_of_two_mem {α : Type*} {s : Finset α}
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) : 2 ≤ s.card := by
  classical
  have hsub : ({x, y} : Finset α) ⊆ s := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_pair hne] at hle

private lemma unique_out_edge_of_two_kmerAt_eq {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) {i₁ i₂ : Fin m} (hi12 : i₁ ≠ i₂)
    {c₁ c₂ : Fin (n - k)}
    (heq : kp1merAt k (X i₁) c₁ = kp1merAt k (X i₂) c₂)
    {f : Seq (k + 1)} (hf : f ∈ spectrum k X)
    (hinit : Fin.init f = kmerAt k (X i₁) ⟨c₁.val, by omega⟩) :
    f = kp1merAt k (X i₁) c₁ := by
  rw [mem_spectrum] at hf
  rcases hf with ⟨j, d, rfl⟩
  rw [init_kp1merAt] at hinit
  have hu : kmerAt k (X i₁) ⟨c₁.val, by omega⟩ = kmerAt k (X i₂) ⟨c₂.val, by omega⟩ := by
    simpa [init_kp1merAt] using congr_arg Fin.init heq
  have hj : j = i₁ ∨ j = i₂ := by
    by_contra hnot
    push Not at hnot
    have hle := nodeMultiplicity_le_two_of_not_eventA_not_eventB_not_eventC hk2 (by omega)
      hA hB hC (kmerAt k (X i₁) ⟨c₁.val, by omega⟩)
    rw [nodeMultiplicity_eq_card_filter] at hle
    let p₁ : Fin m × Fin (n + 1 - k) := (i₁, ⟨c₁.val, by omega⟩)
    let p₂ : Fin m × Fin (n + 1 - k) := (i₂, ⟨c₂.val, by omega⟩)
    let p₃ : Fin m × Fin (n + 1 - k) := (j, ⟨d.val, by omega⟩)
    have hsub : ({p₁, p₂, p₃} : Finset (Fin m × Fin (n + 1 - k))) ⊆
        Finset.univ.filter fun p ↦
          kmerAt k (X p.1) p.2 = kmerAt k (X i₁) ⟨c₁.val, by omega⟩ := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hp with rfl | rfl | rfl
      · rfl
      · exact hu.symm
      · exact hinit
    have hcard := Finset.card_le_card hsub
    have h3 : ({p₁, p₂, p₃} : Finset (Fin m × Fin (n + 1 - k))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h ↦ hnot.2 (congr_arg Prod.fst h).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hi12 (congr_arg Prod.fst h),
          fun h ↦ hnot.1 (congr_arg Prod.fst h).symm⟩
    omega
  rcases hj with rfl | rfl
  · have hd : d = c₁ := by
      by_contra hne
      have hne' : (⟨d.val, by omega⟩ : Fin (n + 1 - k)) ≠ ⟨c₁.val, by omega⟩ := by
        intro h; apply hne; ext; simpa using congr_arg Fin.val h
      exact hA (mem_eventA.mpr ⟨j, ⟨d.val, by omega⟩, ⟨c₁.val, by omega⟩, hne', hinit⟩)
    rw [hd]
  · have hd : d = c₂ := by
      by_contra hne
      have hne' : (⟨d.val, by omega⟩ : Fin (n + 1 - k)) ≠ ⟨c₂.val, by omega⟩ := by
        intro h; apply hne; ext; simpa using congr_arg Fin.val h
      exact hA (mem_eventA.mpr ⟨j, ⟨d.val, by omega⟩, ⟨c₂.val, by omega⟩, hne', hinit.trans hu⟩)
    rw [hd, heq]

private lemma two_le_nodeMultiplicity_of_two_kmerAt_eq {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) (hspec : spectrum k X' = spectrum k X)
    (s : ℕ) (i₁ i₂ : Fin m) (a₁ a₂ : Fin (n + 1 - k))
    (hs : a₁.val = s) (hi12 : i₁ ≠ i₂)
    (heq : kmerAt k (X i₁) a₁ = kmerAt k (X i₂) a₂) :
    2 ≤ nodeMultiplicity k X' (kmerAt k (X i₁) a₁) := by
  have ha1 := pos_and_lt_of_kmerAt_eq_of_not_eventC (by omega) hC
    (fun h ↦ hi12 (congr_arg Prod.fst h)) heq
  have ha2 := pos_and_lt_of_kmerAt_eq_of_not_eventC (by omega) hC
    (fun h ↦ hi12.symm (congr_arg Prod.fst h)) heq.symm
  let c₁ : Fin (n - k) := ⟨a₁.val - 1, by omega⟩
  let c₂ : Fin (n - k) := ⟨a₂.val - 1, by omega⟩
  let e₁ : Seq (k + 1) := kp1merAt k (X i₁) c₁
  let e₂ : Seq (k + 1) := kp1merAt k (X i₂) c₂
  have htail1 : Fin.tail e₁ = kmerAt k (X i₁) a₁ := by
    dsimp [e₁, c₁]
    rw [tail_kp1merAt]
    congr 2
    dsimp
    omega
  have htail2 : Fin.tail e₂ = kmerAt k (X i₁) a₁ := by
    dsimp [e₂, c₂]
    rw [tail_kp1merAt, heq]
    congr 2
    dsimp
    omega
  by_cases he12 : e₁ = e₂
  · have hu : kmerAt k (X i₁) ⟨c₁.val, by omega⟩ = kmerAt k (X i₂) ⟨c₂.val, by omega⟩ := by
      simpa [e₁, e₂, init_kp1merAt] using congr_arg Fin.init he12
    have hlt : c₁.val < s := by dsimp [c₁]; omega
    have hrec := two_le_nodeMultiplicity_of_two_kmerAt_eq hk2 hkn hA hB hC hspec c₁.val
      i₁ i₂ ⟨c₁.val, by omega⟩ ⟨c₂.val, by omega⟩ rfl hi12 hu
    have hrec' : 1 < (Finset.univ.filter fun p : Fin m × Fin (n + 1 - k) ↦
        kmerAt k (X' p.1) p.2 = kmerAt k (X i₁) ⟨c₁.val, by omega⟩).card := by
      rw [← nodeMultiplicity_eq_card_filter]; omega
    rw [Finset.one_lt_card_iff] at hrec'
    rcases hrec' with ⟨⟨r₁, d₁⟩, ⟨r₂, d₂⟩, hd₁, hd₂, hne_d⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
    have hd1_lt : d₁.val < n - k := by
      by_contra hge
      have hd1_eq : d₁ = ⟨n - k, by omega⟩ := by ext; dsimp; omega
      rw [hd1_eq] at hd₁
      rcases end_kmerAt_exists_of_spectrum_eq hkn hC hspec r₁ with ⟨j, hj⟩
      have heq_end : kmerAt k (X j) ⟨n - k, by omega⟩ =
          kmerAt k (X i₁) ⟨c₁.val, by omega⟩ := hj.symm.trans hd₁
      have hne_c1 : (⟨n - k, by omega⟩ : Fin (n + 1 - k)) ≠ ⟨c₁.val, by omega⟩ := by
        intro h; have hv := congr_arg Fin.val h; dsimp [c₁] at hv; omega
      exact hC (mem_eventC.mpr
        (Or.inr ⟨by omega, j, i₁, ⟨c₁.val, by omega⟩, Or.inl hne_c1, heq_end⟩))
    have hd2_lt : d₂.val < n - k := by
      by_contra hge
      have hd2_eq : d₂ = ⟨n - k, by omega⟩ := by ext; dsimp; omega
      rw [hd2_eq] at hd₂
      rcases end_kmerAt_exists_of_spectrum_eq hkn hC hspec r₂ with ⟨j, hj⟩
      have heq_end : kmerAt k (X j) ⟨n - k, by omega⟩ =
          kmerAt k (X i₁) ⟨c₁.val, by omega⟩ := hj.symm.trans hd₂
      have hne_c1 : (⟨n - k, by omega⟩ : Fin (n + 1 - k)) ≠ ⟨c₁.val, by omega⟩ := by
        intro h; have hv := congr_arg Fin.val h; dsimp [c₁] at hv; omega
      exact hC (mem_eventC.mpr
        (Or.inr ⟨by omega, j, i₁, ⟨c₁.val, by omega⟩, Or.inl hne_c1, heq_end⟩))
    have hf1 : kp1merAt k (X' r₁) ⟨d₁.val, hd1_lt⟩ = e₁ := by
      refine unique_out_edge_of_two_kmerAt_eq hk2 hkn hA hB hC hi12 he12 ?_ ?_
      · rw [← hspec, mem_spectrum]; exact ⟨r₁, ⟨d₁.val, hd1_lt⟩, rfl⟩
      · rw [init_kp1merAt]; exact hd₁
    have hf2 : kp1merAt k (X' r₂) ⟨d₂.val, hd2_lt⟩ = e₁ := by
      refine unique_out_edge_of_two_kmerAt_eq hk2 hkn hA hB hC hi12 he12 ?_ ?_
      · rw [← hspec, mem_spectrum]; exact ⟨r₂, ⟨d₂.val, hd2_lt⟩, rfl⟩
      · rw [init_kp1merAt]; exact hd₂
    rw [nodeMultiplicity_eq_card_filter]
    refine two_le_card_filter_of_two_mem
      (x := (r₁, ⟨d₁.val + 1, by omega⟩)) (y := (r₂, ⟨d₂.val + 1, by omega⟩)) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← tail_kp1merAt k (X' r₁) ⟨d₁.val, hd1_lt⟩, hf1, htail1]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← tail_kp1merAt k (X' r₂) ⟨d₂.val, hd2_lt⟩, hf2, htail1]
    · intro h
      have hr : r₁ = r₂ := congr_arg Prod.fst h
      have hd : d₁ = d₂ := by
        ext
        have hv := congr_arg (fun p : Fin m × Fin (n + 1 - k) ↦ p.2.val) h
        dsimp at hv
        omega
      exact hne_d (Prod.ext hr hd)
  · have hmem1 : e₁ ∈ spectrum k X' := by
      rw [hspec, mem_spectrum]; exact ⟨i₁, c₁, rfl⟩
    have hmem2 : e₂ ∈ spectrum k X' := by
      rw [hspec, mem_spectrum]; exact ⟨i₂, c₂, rfl⟩
    rw [mem_spectrum] at hmem1 hmem2
    rcases hmem1 with ⟨r₁, b₁, hb₁⟩
    rcases hmem2 with ⟨r₂, b₂, hb₂⟩
    rw [nodeMultiplicity_eq_card_filter]
    refine two_le_card_filter_of_two_mem
      (x := (r₁, ⟨b₁.val + 1, by omega⟩)) (y := (r₂, ⟨b₂.val + 1, by omega⟩)) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← tail_kp1merAt k (X' r₁) b₁, hb₁, htail1]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← tail_kp1merAt k (X' r₂) b₂, hb₂, htail2]
    · intro h
      apply he12
      have hr : r₁ = r₂ := congr_arg Prod.fst h
      have hb : b₁ = b₂ := by
        ext
        have hv := congr_arg (fun p ↦ p.2.val) h
        dsimp at hv
        omega
      rw [← hb₁, ← hb₂, hr, hb]
termination_by s

/-- Under `2 ≤ k < n` and `X ∉ eventA m n k ∪ eventB m n k ∪ eventC m n k`, if
`spectrum k X' = spectrum k X`, then `nodeMultiplicity k X v ≤ nodeMultiplicity k X' v` for every
node `v : Seq k`. -/
theorem nodeMultiplicity_le_of_spectrum_eq {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) (hspec : spectrum k X' = spectrum k X) (v : Seq k) :
    nodeMultiplicity k X v ≤ nodeMultiplicity k X' v := by
  have hle2 := nodeMultiplicity_le_two_of_not_eventA_not_eventB_not_eventC hk2 (by omega) hA hB hC v
  rcases (by omega : nodeMultiplicity k X v = 0 ∨
      nodeMultiplicity k X v = 1 ∨ nodeMultiplicity k X v = 2) with h0 | h1 | h2
  · omega
  · rw [h1]
    have hpos : 0 < nodeMultiplicity k X v := by omega
    rw [nodeMultiplicity_eq_card_filter, Finset.card_pos] at hpos
    rcases hpos with ⟨⟨i, a⟩, ha⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    by_cases ha_lt : a.val < n - k
    · have hmem : kp1merAt k (X i) ⟨a.val, ha_lt⟩ ∈ spectrum k X' := by
        rw [hspec, mem_spectrum]; exact ⟨i, ⟨a.val, ha_lt⟩, rfl⟩
      rw [mem_spectrum] at hmem
      rcases hmem with ⟨r, b, hb⟩
      rw [nodeMultiplicity_eq_card_filter, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
        Finset.card_pos]
      refine ⟨(r, ⟨b.val, by omega⟩), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hinit := congr_arg Fin.init hb
      simp only [init_kp1merAt] at hinit
      exact hinit.trans ha
    · have ha_pos : 0 < a.val := by omega
      have hmem : kp1merAt k (X i) ⟨a.val - 1, by omega⟩ ∈ spectrum k X' := by
        rw [hspec, mem_spectrum]; exact ⟨i, ⟨a.val - 1, by omega⟩, rfl⟩
      rw [mem_spectrum] at hmem
      rcases hmem with ⟨r, b, hb⟩
      rw [nodeMultiplicity_eq_card_filter, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
        Finset.card_pos]
      refine ⟨(r, ⟨b.val + 1, by omega⟩), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have htail := congr_arg Fin.tail hb
      simp only [tail_kp1merAt] at htail
      refine htail.trans ?_
      rw [← ha]
      congr 2
      omega
  · rw [h2]
    have hgt1 : 1 < nodeMultiplicity k X v := by omega
    rw [nodeMultiplicity_eq_card_filter, Finset.one_lt_card_iff] at hgt1
    rcases hgt1 with ⟨⟨i₁, a₁⟩, ⟨i₂, a₂⟩, ha₁, ha₂, hne⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    have hi12 : i₁ ≠ i₂ := by
      intro h
      subst h
      exact hne (Prod.ext rfl (by
        by_contra hab
        exact hA (mem_eventA.mpr ⟨i₁, a₁, a₂, hab, ha₁.trans ha₂.symm⟩)))
    rw [← ha₁]
    exact two_le_nodeMultiplicity_of_two_kmerAt_eq hk2 hkn hA hB hC hspec a₁.val i₁ i₂ a₁ a₂ rfl
      hi12 (ha₁.trans ha₂.symm)

/-- Full determination of node multiplicities (`\label{lm:fulldet}`, `main.tex` lines 571–575 &
Appendix B lines 930–933):
Suppose $2 \le k < n$ and $\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup \mathcal{C}$.
Then for any valid solution $\tilde{\mathcal{X}}$ with
$\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$, every node $\mathbf{v} \in \{0,1\}^k$
has the same multiplicity in $\tilde{\mathcal{X}}$ as in $\mathcal{X}$:
$\mu_{\tilde{\mathcal{X}}}(\mathbf{v}) = \mu_{\mathcal{X}}(\mathbf{v})$. -/
theorem lemma_fulldet {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) {X X' : SeqEnsemble m n}
    (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k) (hC : X ∉ eventC m n k)
    (hspec : spectrum k X' = spectrum k X) (v : Seq k) :
    nodeMultiplicity k X' v = nodeMultiplicity k X v := by
  have hsum : ∑ w : Seq k, nodeMultiplicity k X w = ∑ w : Seq k, nodeMultiplicity k X' w := by
    rw [sum_nodeMultiplicity, sum_nodeMultiplicity]
  have hle : ∀ w ∈ (Finset.univ : Finset (Seq k)),
      nodeMultiplicity k X w ≤ nodeMultiplicity k X' w :=
    fun w _ ↦ nodeMultiplicity_le_of_spectrum_eq hk2 hkn hA hB hC hspec w
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum v (Finset.mem_univ v)).symm

/-- Full determination of edge multiplicities (`\label{lm:fulldet}`, `main.tex` lines 571–575,
591):
Suppose $2 \le k < n$ and $\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup \mathcal{C}$.
Then for any $\tilde{\mathcal{X}}$ with
$\mathcal{Y}(\tilde{\mathcal{X}}) = \mathcal{Y}(\mathcal{X})$,
every $(k+1)$-mer edge $e \in \{0,1\}^{k+1}$ has the same multiplicity in $\tilde{\mathcal{X}}$
as in $\mathcal{X}$:
$\mu_{\tilde{\mathcal{X}}}(e) = \mu_{\mathcal{X}}(e)$. -/
theorem lemma_fulldet_edge {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) {X X' : SeqEnsemble m n}
    (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k) (hC : X ∉ eventC m n k)
    (hspec : spectrum k X' = spectrum k X) (e : Seq (k + 1)) :
    edgeMultiplicity k X' e = edgeMultiplicity k X e := by
  have hle : ∀ f ∈ (Finset.univ : Finset (Seq (k + 1))),
      edgeMultiplicity k X f ≤ edgeMultiplicity k X' f := by
    intro f _
    have hle2 := edgeMultiplicity_le_two_of_not_eventA_not_eventB_not_eventC hk2 (by omega)
      hA hB hC f
    rcases (by omega : edgeMultiplicity k X f = 0 ∨
        edgeMultiplicity k X f = 1 ∨ edgeMultiplicity k X f = 2) with h0 | h1 | h2
    · omega
    · rw [h1, one_le_edgeMultiplicity_iff_mem_spectrum, hspec,
        ← one_le_edgeMultiplicity_iff_mem_spectrum, h1]
    · rw [h2]
      have hgt1 : 1 < edgeMultiplicity k X f := by omega
      rw [edgeMultiplicity_eq_card_filter, Finset.one_lt_card_iff] at hgt1
      rcases hgt1 with ⟨⟨i₁, c₁⟩, ⟨i₂, c₂⟩, hc₁, hc₂, hne⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      have hi12 : i₁ ≠ i₂ := by
        intro h
        subst h
        apply hne
        ext
        · rfl
        · have hle1 := seqEdgeMult_le_one_of_not_eventA hA i₁ f
          rw [seqEdgeMult_def, Finset.card_le_one] at hle1
          exact congr_arg Fin.val (hle1 c₁ (by simp [hc₁]) c₂ (by simp [hc₂]))
      have he12 : kp1merAt k (X i₁) c₁ = kp1merAt k (X i₂) c₂ := hc₁.trans hc₂.symm
      have hu : kmerAt k (X i₁) ⟨c₁.val, by omega⟩ = kmerAt k (X i₂) ⟨c₂.val, by omega⟩ := by
        simpa [init_kp1merAt] using congr_arg Fin.init he12
      have hnode := two_le_nodeMultiplicity_of_two_kmerAt_eq hk2 hkn hA hB hC hspec c₁.val
        i₁ i₂ ⟨c₁.val, by omega⟩ ⟨c₂.val, by omega⟩ rfl hi12 hu
      have hnode' : 1 < (Finset.univ.filter fun p : Fin m × Fin (n + 1 - k) ↦
          kmerAt k (X' p.1) p.2 = kmerAt k (X i₁) ⟨c₁.val, by omega⟩).card := by
        rw [← nodeMultiplicity_eq_card_filter]; omega
      rw [Finset.one_lt_card_iff] at hnode'
      rcases hnode' with ⟨⟨r₁, d₁⟩, ⟨r₂, d₂⟩, hd₁, hd₂, hne_d⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
      have hd1_lt : d₁.val < n - k := by
        by_contra hge
        have hd1_eq : d₁ = ⟨n - k, by omega⟩ := by ext; dsimp; omega
        rw [hd1_eq] at hd₁
        rcases end_kmerAt_exists_of_spectrum_eq hkn hC hspec r₁ with ⟨j, hj⟩
        have heq_end : kmerAt k (X j) ⟨n - k, by omega⟩ =
            kmerAt k (X i₁) ⟨c₁.val, by omega⟩ := hj.symm.trans hd₁
        have hne_c1 : (⟨n - k, by omega⟩ : Fin (n + 1 - k)) ≠ ⟨c₁.val, by omega⟩ := by
          intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
        exact hC (mem_eventC.mpr
          (Or.inr ⟨by omega, j, i₁, ⟨c₁.val, by omega⟩, Or.inl hne_c1, heq_end⟩))
      have hd2_lt : d₂.val < n - k := by
        by_contra hge
        have hd2_eq : d₂ = ⟨n - k, by omega⟩ := by ext; dsimp; omega
        rw [hd2_eq] at hd₂
        rcases end_kmerAt_exists_of_spectrum_eq hkn hC hspec r₂ with ⟨j, hj⟩
        have heq_end : kmerAt k (X j) ⟨n - k, by omega⟩ =
            kmerAt k (X i₁) ⟨c₁.val, by omega⟩ := hj.symm.trans hd₂
        have hne_c1 : (⟨n - k, by omega⟩ : Fin (n + 1 - k)) ≠ ⟨c₁.val, by omega⟩ := by
          intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
        exact hC (mem_eventC.mpr
          (Or.inr ⟨by omega, j, i₁, ⟨c₁.val, by omega⟩, Or.inl hne_c1, heq_end⟩))
      have hf1 : kp1merAt k (X' r₁) ⟨d₁.val, hd1_lt⟩ = f := by
        rw [← hc₁]
        refine unique_out_edge_of_two_kmerAt_eq hk2 hkn hA hB hC hi12 he12 ?_ ?_
        · rw [← hspec, mem_spectrum]; exact ⟨r₁, ⟨d₁.val, hd1_lt⟩, rfl⟩
        · rw [init_kp1merAt]; exact hd₁
      have hf2 : kp1merAt k (X' r₂) ⟨d₂.val, hd2_lt⟩ = f := by
        rw [← hc₁]
        refine unique_out_edge_of_two_kmerAt_eq hk2 hkn hA hB hC hi12 he12 ?_ ?_
        · rw [← hspec, mem_spectrum]; exact ⟨r₂, ⟨d₂.val, hd2_lt⟩, rfl⟩
        · rw [init_kp1merAt]; exact hd₂
      rw [edgeMultiplicity_eq_card_filter]
      refine two_le_card_filter_of_two_mem
        (x := (r₁, ⟨d₁.val, hd1_lt⟩)) (y := (r₂, ⟨d₂.val, hd2_lt⟩)) ?_ ?_ ?_
      · simp [hf1]
      · simp [hf2]
      · intro h
        have hr : r₁ = r₂ := congr_arg Prod.fst h
        have hd : d₁ = d₂ := by
          ext
          exact congr_arg (fun p : Fin m × Fin (n - k) ↦ p.2.val) h
        exact hne_d (Prod.ext hr hd)
  have hsum : ∑ f : Seq (k + 1), edgeMultiplicity k X f =
      ∑ f : Seq (k + 1), edgeMultiplicity k X' f := by
    rw [sum_edgeMultiplicity, sum_edgeMultiplicity]
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum e (Finset.mem_univ e)).symm

end Papers.arxiv_2305_05820
