module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Differential Calculus on
   Hypergraphs and Mayer-Vietoris Sequences for the Constrained Persistent Homology",
   arXiv:2310.13449 (v1, arXiv:2310.13449v1), https://arxiv.org/abs/2310.13449. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_13449.HypergraphKoszulCounterexamples
public import TauCeti.RingTheory.KoszulComplex.Basis

/-!
# Section 3 Koszul Boundary Spans and Examples 3.7–3.8

Formalization of explicit Koszul boundary image/kernel spans and Section 3 Examples 3.7 and
3.8(1)–(5) (`\label{ex-vmqwe01}`, `lines 740–892`, re-exporting Examples 3.9–3.10 from
`HypergraphKoszulCounterexamples`) of Shiquan Ren, *Differential Calculus on Hypergraphs and
Mayer-Vietoris Sequences for the Constrained Persistent Homology* (`arXiv:2310.13449v1`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_13449

noncomputable section

open CategoryTheory CliffordAlgebra
open scoped BigOperators Hypergraph PreAbstractSimplicialComplex

/-! ### 1. Explicit Vertex Wedges and Koszul Image/Kernel Spans -/

section WedgeSpans
variable {V : Type*}

/-- Standard degree-$1$ vertex generator `e_i` in `⋀[R]^1 (V →₀ R)`. -/
@[expose] def vertexWedge1 (R : Type*) [CommRing R] (i : V) : ⋀[R]^1 (V →₀ R) :=
  exteriorPower.ιMulti R 1 ![Finsupp.single i 1]
/-- Definitional formula for `vertexWedge1`. -/
theorem vertexWedge1_def (R : Type*) [CommRing R] (i : V) :
    vertexWedge1 R i = exteriorPower.ιMulti R 1 ![Finsupp.single i 1] := rfl

/-- Standard degree-$2$ vertex wedge `e_i ∧ e_j` in `⋀[R]^2 (V →₀ R)`. -/
@[expose] def vertexWedge2 (R : Type*) [CommRing R] (i j : V) : ⋀[R]^2 (V →₀ R) :=
  exteriorPower.ιMulti R 2 ![Finsupp.single i 1, Finsupp.single j 1]
/-- Definitional formula for `vertexWedge2`. -/
theorem vertexWedge2_def (R : Type*) [CommRing R] (i j : V) :
    vertexWedge2 R i j = exteriorPower.ιMulti R 2 ![Finsupp.single i 1, Finsupp.single j 1] := rfl

/-- Standard degree-$3$ vertex wedge `e_i ∧ e_j ∧ e_k` in `⋀[R]^3 (V →₀ R)`. -/
@[expose] def vertexWedge3 (R : Type*) [CommRing R] (i j k : V) : ⋀[R]^3 (V →₀ R) :=
  exteriorPower.ιMulti R 3 ![Finsupp.single i 1, Finsupp.single j 1, Finsupp.single k 1]
/-- Definitional formula for `vertexWedge3`. -/
theorem vertexWedge3_def (R : Type*) [CommRing R] (i j k : V) : vertexWedge3 R i j k =
    exteriorPower.ιMulti R 3 ![Finsupp.single i 1, Finsupp.single j 1, Finsupp.single k 1] := rfl

variable {R : Type*} [CommRing R]

/-- Explicit evaluation of $\delta_1(w)(e_i)$ under `exteriorPower.zeroEquiv`. -/
theorem zeroEquiv_koszulWeightDiff_vertexWedge1 (w : V → R) (i : V) :
    exteriorPower.zeroEquiv R (V →₀ R) (koszulWeightDiff w 0 (vertexWedge1 R i)) = -w i := by
  have hf : (![Finsupp.single i (1 : R)] : Fin 1 → V →₀ R) =
      fun p ↦ Finsupp.single (![i] p) (1 : R) := by ext p; fin_cases p; rfl
  rw [vertexWedge1_def, hf, koszulWeightDiff_ιMulti, Fin.sum_univ_one]
  simp

/-- Explicit evaluation of $\delta_2(w)(e_i \wedge e_j)$ (`lines 774–780`). -/
theorem koszulWeightDiff_vertexWedge2 (w : V → R) (i j : V) :
    koszulWeightDiff w 1 (vertexWedge2 R i j) =
      -(w i • vertexWedge1 R j - w j • vertexWedge1 R i) := by
  have hf : (![Finsupp.single i (1 : R), Finsupp.single j 1] : Fin 2 → V →₀ R) =
      fun p ↦ Finsupp.single (![i, j] p) (1 : R) := by ext p; fin_cases p <;> rfl
  have hr0 : (fun q : Fin 1 ↦ Finsupp.single ((0 : Fin 2).removeNth ![i, j] q) (1 : R)) =
      ![Finsupp.single j 1] := by ext q; fin_cases q; rfl
  have hr1 : (fun q : Fin 1 ↦ Finsupp.single ((1 : Fin 2).removeNth ![i, j] q) (1 : R)) =
      ![Finsupp.single i 1] := by ext q; fin_cases q; rfl
  rw [vertexWedge2_def, hf, koszulWeightDiff_ιMulti, Fin.sum_univ_two, hr0, hr1,
    ← vertexWedge1_def, ← vertexWedge1_def]
  simp only [Fin.val_zero, Fin.val_one]
  norm_num; module

/-- Explicit evaluation of $\delta_3(w)(e_i \wedge e_j \wedge e_k)$ (`lines 810, 829`). -/
theorem koszulWeightDiff_vertexWedge3 (w : V → R) (i j k : V) :
    koszulWeightDiff w 2 (vertexWedge3 R i j k) =
      -(w i • vertexWedge2 R j k - w j • vertexWedge2 R i k + w k • vertexWedge2 R i j) := by
  have hf : (![Finsupp.single i (1 : R), Finsupp.single j 1, Finsupp.single k 1] :
        Fin 3 → V →₀ R) = fun p ↦ Finsupp.single (![i, j, k] p) (1 : R) := by
    ext p; fin_cases p <;> rfl
  have hr0 : (fun q : Fin 2 ↦ Finsupp.single ((0 : Fin 3).removeNth ![i, j, k] q) (1 : R)) =
      ![Finsupp.single j 1, Finsupp.single k 1] := by ext q; fin_cases q <;> rfl
  have hr1 : (fun q : Fin 2 ↦ Finsupp.single ((1 : Fin 3).removeNth ![i, j, k] q) (1 : R)) =
      ![Finsupp.single i 1, Finsupp.single k 1] := by ext q; fin_cases q <;> rfl
  have hr2 : (fun q : Fin 2 ↦ Finsupp.single ((2 : Fin 3).removeNth ![i, j, k] q) (1 : R)) =
      ![Finsupp.single i 1, Finsupp.single j 1] := by ext q; fin_cases q <;> rfl
  rw [vertexWedge3_def, hf, koszulWeightDiff_ιMulti, Fin.sum_univ_three, hr0, hr1, hr2,
    ← vertexWedge2_def, ← vertexWedge2_def, ← vertexWedge2_def]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; module

/-- The image of $\delta_1(w)$ under `exteriorPower.zeroEquiv` is `Ideal.span (Set.range w)`. -/
theorem map_zeroEquiv_range_koszulWeightDiff_zero (w : V → R) :
    (LinearMap.range (koszulWeightDiff w 0)).map (exteriorPower.zeroEquiv R (V →₀ R)).toLinearMap =
      Ideal.span (Set.range w) := by
  rw [koszulWeightDiff_def, LinearMap.range_neg,
    TauCeti.map_zeroEquiv_range_koszulDifferential_zero]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Submodule.sum_mem _ fun v _ ↦
      Submodule.smul_mem _ (f v) (Ideal.subset_span ⟨v, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    exact ⟨Finsupp.single v 1, by simp⟩

private lemma span_neg_set_eq {M : Type*} [AddCommGroup M] [Module R M] (S : Set M) :
    Submodule.span R ((fun x ↦ -x) '' S) = Submodule.span R S := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr fun x hx ↦ ?_)
  · rintro _ ⟨x, hx, rfl⟩; exact neg_mem (Submodule.subset_span hx)
  · rw [← neg_neg x]; exact neg_mem (Submodule.subset_span ⟨x, hx, rfl⟩)

private lemma span_range_orderEmb_eq_top [LinearOrder V] (n : ℕ) :
    Submodule.span R (Set.range fun e : Fin n ↪o V ↦
      exteriorPower.ιMulti R n (fun a ↦ Finsupp.single (e a) (1 : R))) = ⊤ := by
  classical
  let b : Module.Basis V R (V →₀ R) := Finsupp.basisSingleOne
  have htop := exteriorPower.ιMulti_family_span_of_span R b.span_eq (n := n)
  have hset : Set.range (exteriorPower.ιMulti_family R n b) =
      Set.range fun e : Fin n ↪o V ↦
        exteriorPower.ιMulti R n (fun a ↦ Finsupp.single (e a) (1 : R)) := by
    ext z; constructor
    · rintro ⟨s, rfl⟩
      refine ⟨Set.powersetCard.ofFinEmbEquiv.symm s, ?_⟩
      simp only [exteriorPower.ιMulti_family, b, Finsupp.coe_basisSingleOne]; rfl
    · rintro ⟨e, rfl⟩
      refine ⟨Set.powersetCard.ofFinEmbEquiv e, ?_⟩
      simp only [exteriorPower.ιMulti_family, Equiv.symm_apply_apply, b,
        Finsupp.coe_basisSingleOne]; rfl
  rwa [← hset]

/-- Explicit span formula for $\mathrm{im}\,\delta_2(w)$ over any linearly ordered vertex type
(`lines 783, 811, 830`). -/
theorem range_koszulWeightDiff_one [LinearOrder V] (w : V → R) :
    LinearMap.range (koszulWeightDiff w 1) =
      Submodule.span R {x | ∃ i j : V, i < j ∧ x = w i • vertexWedge1 R j - w j • vertexWedge1 R i}
      := by
  rw [← Submodule.map_top, ← span_range_orderEmb_eq_top (V := V) (R := R) 2, LinearMap.map_span]
  let S : Set (⋀[R]^1 (V →₀ R)) :=
    {x | ∃ i j : V, i < j ∧ x = w i • vertexWedge1 R j - w j • vertexWedge1 R i}
  have himg : koszulWeightDiff w 1 '' (Set.range fun e : Fin 2 ↪o V ↦
      exteriorPower.ιMulti R 2 (fun a ↦ Finsupp.single (e a) (1 : R))) = (fun x ↦ -x) '' S := by
    ext y; constructor
    · rintro ⟨_, ⟨e, rfl⟩, rfl⟩; dsimp only
      have he : (fun a : Fin 2 ↦ Finsupp.single (e a) (1 : R)) =
          ![Finsupp.single (e 0) 1, Finsupp.single (e 1) 1] := by ext a; fin_cases a <;> rfl
      rw [he, ← vertexWedge2_def, koszulWeightDiff_vertexWedge2]
      exact ⟨_, ⟨e 0, e 1, e.strictMono (by decide), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, j, hij, rfl⟩, rfl⟩
      let e : Fin 2 ↪o V := OrderEmbedding.ofStrictMono ![i, j] fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all
      refine ⟨exteriorPower.ιMulti R 2 (fun a ↦ Finsupp.single (e a) (1 : R)), ⟨e, rfl⟩, ?_⟩
      have he : (fun a : Fin 2 ↦ Finsupp.single (e a) (1 : R)) =
          ![Finsupp.single i 1, Finsupp.single j 1] := by ext a; fin_cases a <;> rfl
      rw [he, ← vertexWedge2_def, koszulWeightDiff_vertexWedge2]
  rw [himg, span_neg_set_eq]

/-- Explicit span formula for $\mathrm{im}\,\delta_3(w)$ over any linearly ordered vertex type
(`lines 810, 829`). -/
theorem range_koszulWeightDiff_two [LinearOrder V] (w : V → R) :
    LinearMap.range (koszulWeightDiff w 2) = Submodule.span R
      {x | ∃ i j k : V, i < j ∧ j < k ∧
        x = w i • vertexWedge2 R j k - w j • vertexWedge2 R i k + w k • vertexWedge2 R i j} := by
  rw [← Submodule.map_top, ← span_range_orderEmb_eq_top (V := V) (R := R) 3, LinearMap.map_span]
  let S : Set (⋀[R]^2 (V →₀ R)) := {x | ∃ i j k : V, i < j ∧ j < k ∧
    x = w i • vertexWedge2 R j k - w j • vertexWedge2 R i k + w k • vertexWedge2 R i j}
  have himg : koszulWeightDiff w 2 '' (Set.range fun e : Fin 3 ↪o V ↦
      exteriorPower.ιMulti R 3 (fun a ↦ Finsupp.single (e a) (1 : R))) = (fun x ↦ -x) '' S := by
    ext y; constructor
    · rintro ⟨_, ⟨e, rfl⟩, rfl⟩; dsimp only
      have he : (fun a : Fin 3 ↦ Finsupp.single (e a) (1 : R)) =
          ![Finsupp.single (e 0) 1, Finsupp.single (e 1) 1, Finsupp.single (e 2) 1] := by
        ext a; fin_cases a <;> rfl
      rw [he, ← vertexWedge3_def, koszulWeightDiff_vertexWedge3]
      exact ⟨_, ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, j, k, hij, hjk, rfl⟩, rfl⟩
      let e : Fin 3 ↪o V := OrderEmbedding.ofStrictMono ![i, j, k] fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp_all [lt_trans hij hjk]
      refine ⟨exteriorPower.ιMulti R 3 (fun a ↦ Finsupp.single (e a) (1 : R)), ⟨e, rfl⟩, ?_⟩
      have he : (fun a : Fin 3 ↦ Finsupp.single (e a) (1 : R)) =
          ![Finsupp.single i 1, Finsupp.single j 1, Finsupp.single k 1] := by
        ext a; fin_cases a <;> rfl
      rw [he, ← vertexWedge3_def, koszulWeightDiff_vertexWedge3]
  rw [himg, span_neg_set_eq]

/-- Whenever `Ideal.span (Set.range w) = ⊤`, `ker (koszulWeightDiff w k) = range (koszulWeightDiff
w (k + 1))` for every `k : ℕ`. -/
theorem ker_koszulWeightDiff_eq_range_of_span_eq_top {w : V → R}
    (hw : Ideal.span (Set.range w) = ⊤) (k : ℕ) :
    LinearMap.ker (koszulWeightDiff w k) = LinearMap.range (koszulWeightDiff w (k + 1)) := by
  have hex := ((vertexKoszulComplex_exact_and_surjective_iff_span_eq_top w).mpr hw).1 k
  rwa [vertexKoszulComplex_exactAt_succ_iff, LinearMap.exact_iff] at hex

end WedgeSpans

/-! ### 2. Example 3.7 (`\label{ex-vmqwe01}`, lines 740–788): Complete Hypergraph on `Fin 2` -/

section Example37
variable {R : Type*} [CommRing R]

/-- Vanishing of degrees `k ≥ 3` in Example 3.7 (`lines 759–765`). -/
theorem ex37_subsingleton_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    Subsingleton (⋀[R]^k (Fin 2 →₀ R)) ∧
      Subsingleton (⋀[R]^k (lowerAdmissibleVertices (completeFinsetHypergraph (Fin 2)) R →₀ R)) ∧
      Subsingleton
        (⋀[R]^k (upperAdmissibleVertices (completeFinsetHypergraph (Fin 2)) R →₀ R)) := by
  classical
  have hc1 : Fintype.card (lowerAdmissibleVertices (completeFinsetHypergraph (Fin 2)) R) = 2 :=
    Fintype.card_congr (lowerAdmissibleEquivUniv
      (lowerAdmissibleVertices_completeFinsetHypergraph (V := Fin 2) (R := R))) |>.trans (by simp)
  have hc2 : Fintype.card (upperAdmissibleVertices (completeFinsetHypergraph (Fin 2)) R) = 2 :=
    Fintype.card_congr (upperAdmissibleEquivUniv
      (upperAdmissibleVertices_completeFinsetHypergraph (V := Fin 2) (R := R))) |>.trans (by simp)
  exact ⟨subsingleton_exteriorPower_of_card_lt (by simp; omega),
    subsingleton_exteriorPower_of_card_lt (by omega),
    subsingleton_exteriorPower_of_card_lt (by omega)⟩

/-- Explicit image of $\delta_1(w)$ and $\delta_2(w)$ on `Fin 2` in Example 3.7 (`lines 774–786`).
-/
theorem ex37_images_fin2 (w : Fin 2 → R) :
    (LinearMap.range (koszulWeightDiff w 0)).map
        (exteriorPower.zeroEquiv R (Fin 2 →₀ R)).toLinearMap =
      Ideal.span ({w 0, w 1} : Set R) ∧
    LinearMap.range (koszulWeightDiff w 1) =
      Submodule.span R ({w 0 • vertexWedge1 R (1 : Fin 2) - w 1 • vertexWedge1 R 0} : Set _) := by
  refine ⟨?_, ?_⟩
  · rw [map_zeroEquiv_range_koszulWeightDiff_zero]
    congr 1; ext r; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
      fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩
  · rw [range_koszulWeightDiff_one]
    congr 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, j, hij, hx⟩ ↦ ?_, fun hx ↦ ⟨0, 1, by decide, hx⟩⟩
    fin_cases i <;> fin_cases j <;> simp_all

/-- Exactness and explicit kernel formulas in Example 3.7 when `Ideal.span {w 0, w 1} = ⊤`
(`lines 776–787`). -/
theorem ex37_kernels_of_span_eq_top {w : Fin 2 → R}
    (hw : Ideal.span ({w 0, w 1} : Set R) = ⊤) :
    LinearMap.ker (koszulWeightDiff w 0) =
      Submodule.span R ({w 0 • vertexWedge1 R (1 : Fin 2) - w 1 • vertexWedge1 R 0} : Set _) ∧
    LinearMap.ker (koszulWeightDiff w 1) = ⊥ := by
  have hrange : Set.range w = ({w 0, w 1} : Set R) := by
    ext r; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
      fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩
  have htop : Ideal.span (Set.range w) = ⊤ := hrange ▸ hw
  rw [ker_koszulWeightDiff_eq_range_of_span_eq_top htop 0,
    ker_koszulWeightDiff_eq_range_of_span_eq_top htop 1, (ex37_images_fin2 w).2]
  refine ⟨rfl, eq_bot_iff.mpr ?_⟩
  have hsub := (ex37_subsingleton_of_three_le (R := R) (k := 3) le_rfl).1
  rintro _ ⟨z, rfl⟩
  rw [Subsingleton.elim z 0, map_zero]; exact zero_mem ⊥

/-- Over a field `K`, any nonzero weight `w : Fin 2 → K` satisfies the exactness formulas of
Example 3.7 (`lines 783–787`). -/
theorem ex37_kernels_of_ne_zero {K : Type*} [Field K] {w : Fin 2 → K} (hw : ∃ i : Fin 2, w i ≠ 0) :
    LinearMap.ker (koszulWeightDiff w 0) =
      Submodule.span K ({w 0 • vertexWedge1 K (1 : Fin 2) - w 1 • vertexWedge1 K 0} : Set _) ∧
    LinearMap.ker (koszulWeightDiff w 1) = ⊥ := by
  apply ex37_kernels_of_span_eq_top
  rw [Ideal.eq_top_iff_one]
  rcases hw with ⟨i, hi⟩
  have hmem : w i ∈ Ideal.span ({w 0, w 1} : Set K) :=
    Ideal.subset_span (by fin_cases i <;> simp)
  simpa [inv_mul_cancel₀ hi] using Ideal.mul_mem_left _ (w i)⁻¹ hmem

end Example37

/-! ### 3. Example 3.8(1)–(5) (`lines 795–892`): Finite Hypergraphs on `Fin (n + 1)` -/

section Example38

/-- The $2$-skeleton simplicial complex $\mathcal{K} = \{\sigma \subseteq \mathrm{Fin}(n+1) \mid
1 \le |\sigma| \le 3\}$ from Example 3.8(1) (`lines 799–801`). -/
def twoSkeletonSimplicial (n : ℕ) : PreAbstractSimplicialComplex (Fin (n + 1)) :=
  ⟨{σ : Finset (Fin (n + 1)) | σ.Nonempty ∧ σ.card ≤ 3},
    fun {_} ⟨hne, hle⟩ ↦ ⟨hne, fun _ hτσ hτ ↦ ⟨hτ, (Finset.card_le_card hτσ).trans hle⟩⟩⟩

/-- Dual independence hypergraph $\mathcal{L} = \{\sigma \subseteq \mathrm{Fin}(n+1) \mid
\sigma \neq \emptyset \wedge |\mathrm{Fin}(n+1) \setminus \sigma| \le 3\}$ from Example 3.8(2)
(`lines 818–820`). -/
def coTwoSkeletonIndependence (n : ℕ) : IndependenceHypergraph (Fin (n + 1)) :=
  ⟨{σ : Finset (Fin (n + 1)) | σ.Nonempty ∧ (Finset.univ \ σ).card ≤ 3},
    fun _ h ↦ h.1,
    fun _ _ ⟨hne, hle⟩ hστ ↦ ⟨hne.mono hστ,
      (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl hστ)).trans hle⟩⟩

/-- For `3 ≤ n`, omitting at most `3` vertices from `Fin (n + 1)` automatically yields a nonempty
hyperedge of cardinality `≥ n - 2` (`line 820`). -/
theorem mem_coTwoSkeletonIndependence_iff_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {σ : Finset (Fin (n + 1))} :
    σ ∈ coTwoSkeletonIndependence n ↔ n - 2 ≤ σ.card := by
  change σ.Nonempty ∧ (Finset.univ \ σ).card ≤ 3 ↔ n - 2 ≤ σ.card
  have hsdiff : (Finset.univ \ σ).card = (n + 1) - σ.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hle : σ.card ≤ n + 1 := by simpa using σ.card_le_univ
  rw [hsdiff, Finset.nonempty_iff_ne_empty]
  refine ⟨fun ⟨_, h⟩ ↦ by omega, fun h ↦ ⟨fun he ↦ ?_, by omega⟩⟩
  rw [he, Finset.card_empty] at h; omega

/-- Admissibility and `n = 2` truncation/span formulas for Example 3.8(1) (`lines 803–816`). -/
theorem ex38_1_admissible_and_n2_spans {R : Type*} [CommRing R] :
    (∀ n : ℕ, lowerAdmissibleVertices (simplicialToHypergraph (twoSkeletonSimplicial n)) R =
      Set.univ) ∧
    (∀ k : ℕ, 4 ≤ k → Subsingleton
      (⋀[R]^k (lowerAdmissibleVertices (simplicialToHypergraph (twoSkeletonSimplicial 2)) R →₀ R)))
    ∧ ∀ w : Fin 3 → R, Ideal.span (Set.range w) = ⊤ →
      LinearMap.ker (koszulWeightDiff w 0) = Submodule.span R
        {x | ∃ i j : Fin 3, i < j ∧ x = w i • vertexWedge1 R j - w j • vertexWedge1 R i} ∧
      LinearMap.ker (koszulWeightDiff w 1) = Submodule.span R
        ({w 0 • vertexWedge2 R (1 : Fin 3) 2 - w 1 • vertexWedge2 R 0 2 +
            w 2 • vertexWedge2 R 0 1} : Set _) ∧
      LinearMap.ker (koszulWeightDiff w 2) = ⊥ := by
  classical
  refine ⟨fun n ↦ lowerAdmissibleVertices_simplicialToHypergraph (twoSkeletonSimplicial n),
    fun k hk ↦ ?_, fun w hw ↦ ?_⟩
  · have hc : Fintype.card
        (lowerAdmissibleVertices (simplicialToHypergraph (twoSkeletonSimplicial 2)) R) = 3 :=
      Fintype.card_congr (simplicialLowerAdmissibleEquiv (twoSkeletonSimplicial 2) R) |>.trans
        (by simp)
    exact subsingleton_exteriorPower_of_card_lt (by omega)
  · rw [ker_koszulWeightDiff_eq_range_of_span_eq_top hw 0,
      ker_koszulWeightDiff_eq_range_of_span_eq_top hw 1,
      ker_koszulWeightDiff_eq_range_of_span_eq_top hw 2,
      range_koszulWeightDiff_one, range_koszulWeightDiff_two]
    refine ⟨rfl, ?_, eq_bot_iff.mpr ?_⟩
    · congr 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨i, j, k, hij, hjk, hx⟩ ↦ ?_, fun hx ↦ ⟨0, 1, 2, by decide, by decide, hx⟩⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    · have hsub : Subsingleton (⋀[R]^4 (Fin 3 →₀ R)) :=
        subsingleton_exteriorPower_of_card_lt (by simp)
      rintro _ ⟨z, rfl⟩; rw [Subsingleton.elim z 0, map_zero]; exact zero_mem ⊥

/-- Admissibility and `n = 2` truncation/span formulas for Example 3.8(2) (`lines 822–835`). -/
theorem ex38_2_admissible_and_n2_spans {R : Type*} [CommRing R] :
    (∀ n : ℕ, upperAdmissibleVertices (coTwoSkeletonIndependence n).toHypergraph R = Set.univ) ∧
    (∀ k : ℕ, 4 ≤ k → Subsingleton
      (⋀[R]^k (upperAdmissibleVertices (coTwoSkeletonIndependence 2).toHypergraph R →₀ R))) ∧
    ∀ w : Fin 3 → R, Ideal.span (Set.range w) = ⊤ →
      LinearMap.ker (koszulWeightDiff w 1) = Submodule.span R
        ({w 0 • vertexWedge2 R (1 : Fin 3) 2 - w 1 • vertexWedge2 R 0 2 +
            w 2 • vertexWedge2 R 0 1} : Set _) ∧
      LinearMap.ker (koszulWeightDiff w 2) = ⊥ :=
  ⟨fun n ↦ upperAdmissibleVertices_toHypergraph (coTwoSkeletonIndependence n),
    fun _ hk ↦ by
      classical
      have hc : Fintype.card
          (upperAdmissibleVertices (coTwoSkeletonIndependence 2).toHypergraph R) = 3 :=
        Fintype.card_congr (independenceUpperAdmissibleEquiv (coTwoSkeletonIndependence 2) R)
          |>.trans (by simp)
      exact subsingleton_exteriorPower_of_card_lt (by omega),
    fun w hw ↦ ⟨(ex38_1_admissible_and_n2_spans.2.2 w hw).2.1,
      (ex38_1_admissible_and_n2_spans.2.2 w hw).2.2⟩⟩

private lemma nontrivial_deg4_and_ker_deg2_ne_bot_of_card_eq_four {α : Type*} [LinearOrder α]
    [Fintype α] (hc : Fintype.card α = 4) (v₀ : α) :
    Nontrivial (⋀[ℚ]^4 (α →₀ ℚ)) ∧
      LinearMap.ker (koszulWeightDiff (fun _ : α ↦ (1 : ℚ)) 2) ≠ ⊥ := by
  let w : α → ℚ := fun _ ↦ 1
  have hnt : Nontrivial (⋀[ℚ]^4 (α →₀ ℚ)) := nontrivial_exteriorPower_of_le_card (by omega)
  refine ⟨hnt, ?_⟩
  have htop : Ideal.span (Set.range w) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self v₀)) isUnit_one
  have hk2 := ker_koszulWeightDiff_eq_range_of_span_eq_top htop 2
  have hk3 := ker_koszulWeightDiff_eq_range_of_span_eq_top htop 3
  have hsub5 : Subsingleton (⋀[ℚ]^5 (α →₀ ℚ)) := subsingleton_exteriorPower_of_card_lt (by omega)
  have hker3 : LinearMap.ker (koszulWeightDiff w 3) = ⊥ := by
    rw [hk3]; refine eq_bot_iff.mpr ?_
    rintro _ ⟨z, rfl⟩; rw [Subsingleton.elim z 0, map_zero]; exact zero_mem ⊥
  obtain ⟨z, hz⟩ := exists_ne (0 : ⋀[ℚ]^4 (α →₀ ℚ))
  intro hbot
  have hmem : koszulWeightDiff w 3 z ∈ LinearMap.ker (koszulWeightDiff w 2) := by
    rw [hk2]; exact ⟨z, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hz0 : z ∈ LinearMap.ker (koszulWeightDiff w 3) := hmem
  rw [hker3, Submodule.mem_bot] at hz0
  exact hz hz0

/-- Counterexample in Example 3.8(1) for `n = 3` (`Fin 4`, `lines 805–815`): degree `4` of
$K_*(\mathcal{K}, 1; \mathbb{Q})$ is nontrivial and $\ker\delta_3(1) \neq 0$ (refuting truncation
above degree `3` when $n \ge 3$). -/
theorem ex38_1_counterexample :
    Nontrivial (⋀[ℚ]^4
      (lowerAdmissibleVertices (simplicialToHypergraph (twoSkeletonSimplicial 3)) ℚ →₀ ℚ)) ∧
    LinearMap.ker (koszulWeightDiff
      (fun _ : lowerAdmissibleVertices (simplicialToHypergraph (twoSkeletonSimplicial 3)) ℚ ↦
        (1 : ℚ)) 2) ≠ ⊥ := by
  classical
  have hc : Fintype.card
      (lowerAdmissibleVertices (simplicialToHypergraph (twoSkeletonSimplicial 3)) ℚ) = 4 :=
    Fintype.card_congr (simplicialLowerAdmissibleEquiv (twoSkeletonSimplicial 3) ℚ) |>.trans
      (by simp)
  exact nontrivial_deg4_and_ker_deg2_ne_bot_of_card_eq_four hc
    ((simplicialLowerAdmissibleEquiv (twoSkeletonSimplicial 3) ℚ).symm 0)

/-- Counterexample in Example 3.8(2) for `n = 3` (`Fin 4`, `lines 824–834`): degree `4` of
$K^*(\mathcal{L}, 1; \mathbb{Q})$ is nontrivial and $\ker\delta_3(1) \neq 0$ (refuting truncation
above degree `3` when $n \ge 3$). -/
theorem ex38_2_counterexample :
    Nontrivial (⋀[ℚ]^4
      (upperAdmissibleVertices (coTwoSkeletonIndependence 3).toHypergraph ℚ →₀ ℚ)) ∧
    LinearMap.ker (koszulWeightDiff
      (fun _ : upperAdmissibleVertices (coTwoSkeletonIndependence 3).toHypergraph ℚ ↦
        (1 : ℚ)) 2) ≠ ⊥ := by
  classical
  have hc : Fintype.card
      (upperAdmissibleVertices (coTwoSkeletonIndependence 3).toHypergraph ℚ) = 4 :=
    Fintype.card_congr (independenceUpperAdmissibleEquiv (coTwoSkeletonIndependence 3) ℚ) |>.trans
      (by simp)
  exact nontrivial_deg4_and_ker_deg2_ne_bot_of_card_eq_four hc
    ((independenceUpperAdmissibleEquiv (coTwoSkeletonIndependence 3) ℚ).symm 0)

/-- Complete $(m+1)$-uniform hypergraph on `Fin (n + 1)` from Example 3.8(3) (`lines 838–844`). -/
def uniformFinHypergraph (n m : ℕ) : Hypergraph (Fin (n + 1)) :=
  ofFinsets {σ : Finset (Fin (n + 1)) | σ.card = m + 1}

/-- Example 3.8(3) (`lines 838–844`): for `1 ≤ m` and `m + 1 ≤ n` over a nontrivial ring `R`,
$V_\mathcal{H} = V^\mathcal{H} = \emptyset$ and all positive Koszul degrees vanish. -/
theorem ex38_3_admissible_empty_and_subsingleton {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n)
    (R : Type*) [CommRing R] [Nontrivial R] :
    lowerAdmissibleVertices (uniformFinHypergraph n m) R = ∅ ∧
      upperAdmissibleVertices (uniformFinHypergraph n m) R = ∅ ∧
      (∀ k : ℕ, Subsingleton
        (⋀[R]^(k + 1) (lowerAdmissibleVertices (uniformFinHypergraph n m) R →₀ R))) ∧
      (∀ k : ℕ, Subsingleton
        (⋀[R]^(k + 1) (upperAdmissibleVertices (uniformFinHypergraph n m) R →₀ R))) := by
  classical
  have hl : lowerAdmissibleVertices (uniformFinHypergraph n m) R = ∅ := by
    ext v; simp only [Set.mem_empty_iff_false, iff_false]; rw [mem_lowerAdmissibleVertices_iff]
    intro h
    have herc : (Finset.univ.erase v).card = n := by simp
    obtain ⟨τ, hτsub, hτc⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase v) (n := m)
      (by omega)
    have hvτ : v ∉ τ := fun hv ↦ (Finset.mem_erase.mp (hτsub hv)).1 rfl
    have hmem : insert v τ ∈ finEdges (uniformFinHypergraph n m) := by
      rw [uniformFinHypergraph, finEdges_ofFinsets, Set.mem_sep_iff, Set.mem_ofPred_eq,
        Finset.card_insert_of_notMem hvτ, hτc]
      exact ⟨rfl, Finset.insert_nonempty v τ⟩
    have her : (insert v τ).erase v = τ := Finset.erase_insert hvτ
    have hbad := h (insert v τ) hmem (Finset.mem_insert_self v τ)
      (by rw [her]; exact Finset.card_pos.mp (by omega))
    rw [her, uniformFinHypergraph, finEdges_ofFinsets, Set.mem_sep_iff, Set.mem_ofPred_eq] at hbad
    omega
  have hu : upperAdmissibleVertices (uniformFinHypergraph n m) R = ∅ := by
    ext v; simp only [Set.mem_empty_iff_false, iff_false]; rw [mem_upperAdmissibleVertices_iff]
    intro h
    have herc : (Finset.univ.erase v).card = n := by simp
    obtain ⟨σ, hσsub, hσc⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase v)
      (n := m + 1) (by omega)
    have hvσ : v ∉ σ := fun hv ↦ (Finset.mem_erase.mp (hσsub hv)).1 rfl
    have hmem : σ ∈ finEdges (uniformFinHypergraph n m) := by
      rw [uniformFinHypergraph, finEdges_ofFinsets, Set.mem_sep_iff, Set.mem_ofPred_eq, hσc]
      exact ⟨rfl, Finset.card_pos.mp (by omega)⟩
    have hbad := h σ hmem hvσ
    rw [uniformFinHypergraph, finEdges_ofFinsets, Set.mem_sep_iff, Set.mem_ofPred_eq,
      Finset.card_insert_of_notMem hvσ, hσc] at hbad
    omega
  have hcl : Fintype.card (lowerAdmissibleVertices (uniformFinHypergraph n m) R) = 0 := by simp [hl]
  have hcu : Fintype.card (upperAdmissibleVertices (uniformFinHypergraph n m) R) = 0 := by simp [hu]
  exact ⟨hl, hu, fun _ ↦ subsingleton_exteriorPower_of_card_lt (by omega),
    fun _ ↦ subsingleton_exteriorPower_of_card_lt (by omega)⟩

/-- Hypergraph $\mathcal{H} = \{\sigma \in \Delta[V] \mid \sigma \cap U \neq \emptyset\}$ from
Example 3.8(4) (`lines 845–848`), stated without decidable-equality parameters via `¬ Disjoint`. -/
def intersectSubHypergraph {V : Type*} (U : Finset V) : Hypergraph V :=
  ofFinsets {σ : Finset V | ¬ Disjoint σ U}

/-- Membership of a finite edge in `intersectSubHypergraph U` (`lines 845–848`). -/
theorem mem_finEdges_intersectSubHypergraph {V : Type*} [DecidableEq V] (U : Finset V)
    {σ : Finset V} : σ ∈ finEdges (intersectSubHypergraph U) ↔ (σ ∩ U).Nonempty := by
  rw [intersectSubHypergraph, finEdges_ofFinsets, Set.mem_sep_iff, Set.mem_ofPred_eq,
    Finset.not_disjoint_iff]
  exact ⟨fun ⟨⟨x, hx, hxU⟩, _⟩ ↦ ⟨x, Finset.mem_inter.mpr ⟨hx, hxU⟩⟩,
    fun ⟨x, hx⟩ ↦ ⟨⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩,
      ⟨x, (Finset.mem_inter.mp hx).1⟩⟩⟩

/-- `intersectSubHypergraph U` is always an independence hypergraph (`line 860`). -/
theorem isIndependenceHypergraph_intersectSubHypergraph {V : Type*} (U : Finset V) :
    IsIndependenceHypergraph (intersectSubHypergraph U) := by
  refine ⟨isFinsetHypergraph_ofFinsets _, fun σ τ hσ hστ ↦ ?_⟩
  rw [intersectSubHypergraph, finEdges_ofFinsets, Set.mem_sep_iff, Set.mem_ofPred_eq] at hσ ⊢
  exact ⟨fun hd ↦ hσ.1 (hd.mono_left hστ), hσ.2.mono hστ⟩

/-- Admissible vertex sets of `intersectSubHypergraph U` (`lines 848–861`): $V^\mathcal{H} = V$, and
when $V \setminus U \neq \emptyset$ over a nontrivial ring `R`, $V_\mathcal{H} = V \setminus U$. -/
theorem admissible_intersectSubHypergraph {V : Type*} [LinearOrder V] (U : Finset V)
    (hu : (U : Set V)ᶜ.Nonempty) (R : Type*) [CommRing R] :
    upperAdmissibleVertices (intersectSubHypergraph U) R = Set.univ ∧
      (Nontrivial R → lowerAdmissibleVertices (intersectSubHypergraph U) R = (U : Set V)ᶜ) := by
  refine ⟨(isIndependenceHypergraph_intersectSubHypergraph U).upperAdmissibleVertices_eq_univ,
    fun hnt ↦ ?_⟩
  ext v
  rw [@mem_lowerAdmissibleVertices_iff _ _ R _ hnt]
  simp only [mem_finEdges_intersectSubHypergraph, Set.mem_compl_iff, Finset.mem_coe]
  refine ⟨fun hv hvin ↦ ?_, fun hvnot σ ⟨x, hx⟩ _ _ ↦ ?_⟩
  · obtain ⟨u, huU⟩ := hu
    have huv : v ≠ u := fun h ↦ huU (h ▸ hvin)
    have hmem : (({v, u} : Finset V) ∩ U).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨by simp, hvin⟩⟩
    have her : ({v, u} : Finset V).erase v = {u} := by
      ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hne, hy⟩ ↦ hy.resolve_left hne, fun hy ↦ ⟨hy ▸ huv.symm, Or.inr hy⟩⟩
    have hbad := hv {v, u} hmem (by simp) (by rw [her]; exact ⟨u, by simp⟩)
    rw [her] at hbad
    rcases hbad with ⟨z, hz⟩
    rw [Finset.mem_inter, Finset.mem_singleton] at hz
    exact huU (hz.1 ▸ hz.2)
  · rw [Finset.mem_inter] at hx
    have hxv : x ≠ v := fun h ↦ hvnot (h ▸ hx.2)
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hx.1⟩, hx.2⟩⟩

/-- Degree bounds and exactness characterizations on `Fin (n + 1)` in Example 3.8(4)
(`lines 849–867`). -/
theorem ex38_4_fin {n : ℕ} {U : Finset (Fin (n + 1))} (hU : U.card ≤ n) {R : Type*} [CommRing R]
    [Nontrivial R] (w : Fin (n + 1) → R) :
    lowerAdmissibleVertices (intersectSubHypergraph U) R = (U : Set (Fin (n + 1)))ᶜ ∧
    upperAdmissibleVertices (intersectSubHypergraph U) R = Set.univ ∧
    (∀ k : ℕ, n + 1 - U.card < k →
      Subsingleton (⋀[R]^k (lowerAdmissibleVertices (intersectSubHypergraph U) R →₀ R))) ∧
    (((∀ k : ℕ, (hypergraphLowerKoszulComplexOfWeight (intersectSubHypergraph U) w).ExactAt (k + 1))
        ∧ Function.Surjective
          (koszulWeightDiff (fun v : lowerAdmissibleVertices (intersectSubHypergraph U) R ↦ w v.1)
            0)) ↔ Ideal.span (w '' (U : Set (Fin (n + 1)))ᶜ) = ⊤) := by
  classical
  have hcne : (U : Set (Fin (n + 1)))ᶜ.Nonempty := by
    have hne : (Uᶜ : Finset (Fin (n + 1))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨u, hu⟩ := hne; exact ⟨u, by simpa using hu⟩
  obtain ⟨hu, hl0⟩ := admissible_intersectSubHypergraph U hcne R
  have hl := hl0 inferInstance
  refine ⟨hl, hu, fun k hk ↦ ?_, ?_⟩
  · have eqc : (U : Set (Fin (n + 1)))ᶜ = ((Uᶜ : Finset (Fin (n + 1))) : Set _) := by simp
    have hcard : Fintype.card (lowerAdmissibleVertices (intersectSubHypergraph U) R) =
        n + 1 - U.card := by
      calc Fintype.card (lowerAdmissibleVertices (intersectSubHypergraph U) R)
          = Fintype.card (Uᶜ : Finset (Fin (n + 1))) :=
            Fintype.card_congr (lowerAdmissibleEquivOfEq (hl.trans eqc))
        _ = (Uᶜ : Finset (Fin (n + 1))).card := Fintype.card_coe _
        _ = n + 1 - U.card := by rw [Finset.card_compl, Fintype.card_fin]
    exact subsingleton_exteriorPower_of_card_lt (by omega)
  · rw [hypergraphLowerKoszulComplexOfWeight_exact_and_surjective_iff_span_eq_top, hl]

/-- Hypergraph $\mathcal{H}' = \{\sigma \in \Delta[V] \mid \sigma \cap U = \emptyset\}$ from Example
3.8(5) (`lines 870–873`). -/
def disjointSubHypergraph {V : Type*} (U : Finset V) : Hypergraph V :=
  ofFinsets {σ : Finset V | σ.Nonempty ∧ Disjoint σ U}

/-- `disjointSubHypergraph U` is always a simplicial hypergraph (`line 873`). -/
theorem isSimplicialHypergraph_disjointSubHypergraph {V : Type*} (U : Finset V) :
    IsSimplicialHypergraph (disjointSubHypergraph U) := by
  refine ⟨isFinsetHypergraph_ofFinsets _, fun σ τ hσ hτ hτσ ↦ ?_⟩
  rw [disjointSubHypergraph, finEdges_ofFinsets, Set.mem_sep_iff, Set.mem_ofPred_eq] at hσ ⊢
  exact ⟨⟨hτ, hσ.1.2.mono_left hτσ⟩, hτ⟩

/-- Admissible vertex sets of `disjointSubHypergraph U` (`lines 873–884`): $V_{\mathcal{H}'} = V$,
and when $V \setminus U \neq \emptyset$ over a nontrivial ring `R`,
$V^{\mathcal{H}'} = V \setminus U$. -/
theorem admissible_disjointSubHypergraph {V : Type*} [LinearOrder V] (U : Finset V)
    (hu : (U : Set V)ᶜ.Nonempty) (R : Type*) [CommRing R] :
    lowerAdmissibleVertices (disjointSubHypergraph U) R = Set.univ ∧
      (Nontrivial R → upperAdmissibleVertices (disjointSubHypergraph U) R = (U : Set V)ᶜ) := by
  refine ⟨(isSimplicialHypergraph_disjointSubHypergraph U).lowerAdmissibleVertices_eq_univ,
    fun hnt ↦ ?_⟩
  ext v
  rw [@mem_upperAdmissibleVertices_iff _ _ R _ hnt]
  simp only [disjointSubHypergraph, finEdges_ofFinsets, Set.mem_ofPred_eq,
    Set.mem_compl_iff, Finset.mem_coe]
  refine ⟨fun hv hvin ↦ ?_, fun hvnot σ ⟨⟨hne, hdisj⟩, _⟩ _ ↦ ?_⟩
  · obtain ⟨u, huU⟩ := hu
    have huv : v ≠ u := fun h ↦ huU (h ▸ hvin)
    have hmem : ({u} : Finset V) ∈ finEdges (disjointSubHypergraph U) := by
      rw [disjointSubHypergraph, finEdges_ofFinsets, Set.mem_sep_iff, Set.mem_ofPred_eq]
      exact ⟨⟨⟨u, by simp⟩, Finset.disjoint_singleton_left.mpr huU⟩, ⟨u, by simp⟩⟩
    rw [disjointSubHypergraph, finEdges_ofFinsets] at hmem
    have hbad := hv {u} hmem (by simpa using huv)
    exact (Finset.disjoint_insert_left.mp hbad.1.2).1 hvin
  · exact ⟨⟨Finset.insert_nonempty v σ, Finset.disjoint_insert_left.mpr ⟨hvnot, hdisj⟩⟩,
      Finset.insert_nonempty v σ⟩

/-- Degree bounds and exactness characterizations on `Fin (n + 1)` in Example 3.8(5)
(`lines 874–891`). -/
theorem ex38_5_fin {n : ℕ} {U : Finset (Fin (n + 1))} (hU : U.card ≤ n) {R : Type*} [CommRing R]
    [Nontrivial R] (w : Fin (n + 1) → R) :
    lowerAdmissibleVertices (disjointSubHypergraph U) R = Set.univ ∧
    upperAdmissibleVertices (disjointSubHypergraph U) R = (U : Set (Fin (n + 1)))ᶜ ∧
    (∀ k : ℕ, n + 1 - U.card < k →
      Subsingleton (⋀[R]^k (upperAdmissibleVertices (disjointSubHypergraph U) R →₀ R))) ∧
    (((∀ k : ℕ, (hypergraphUpperKoszulComplexOfWeight (disjointSubHypergraph U) w).ExactAt (k + 1))
        ∧ Function.Surjective
          (koszulWeightDiff (fun v : upperAdmissibleVertices (disjointSubHypergraph U) R ↦ w v.1)
            0)) ↔ Ideal.span (w '' (U : Set (Fin (n + 1)))ᶜ) = ⊤) := by
  classical
  have hcne : (U : Set (Fin (n + 1)))ᶜ.Nonempty := by
    have hne : (Uᶜ : Finset (Fin (n + 1))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨u, hu⟩ := hne; exact ⟨u, by simpa using hu⟩
  obtain ⟨hl, hu0⟩ := admissible_disjointSubHypergraph U hcne R
  have hu := hu0 inferInstance
  refine ⟨hl, hu, fun k hk ↦ ?_, ?_⟩
  · have eqc : (U : Set (Fin (n + 1)))ᶜ = ((Uᶜ : Finset (Fin (n + 1))) : Set _) := by simp
    have hcard : Fintype.card (upperAdmissibleVertices (disjointSubHypergraph U) R) =
        n + 1 - U.card := by
      calc Fintype.card (upperAdmissibleVertices (disjointSubHypergraph U) R)
          = Fintype.card (Uᶜ : Finset (Fin (n + 1))) :=
            Fintype.card_congr (upperAdmissibleEquivOfEq (hu.trans eqc))
        _ = (Uᶜ : Finset (Fin (n + 1))).card := Fintype.card_coe _
        _ = n + 1 - U.card := by rw [Finset.card_compl, Fintype.card_fin]
    exact subsingleton_exteriorPower_of_card_lt (by omega)
  · rw [hypergraphUpperKoszulComplexOfWeight_exact_and_surjective_iff_span_eq_top, hu]

end Example38

end
end Papers.arxiv_2310_13449
end
