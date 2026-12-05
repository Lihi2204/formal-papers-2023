module

/- Source paper attribution (adapted work):
   Adapted from: Davi Castro-Silva, "Quasirandom additive sets and Cayley hypergraphs",
   arXiv:2305.03012 (v1), https://arxiv.org/abs/2305.03012. Copyright (c) 2023 Davi Castro-Silva,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import Papers.arxiv_2305_03012.CayleyBase

/-!
# Paley and Clique-Paley Hypergraph Examples

This module formalizes the quadratic-residue Paley $k$-graphs $\mathcal{P}^{(k)}(p)$ and
clique-Paley $k$-graphs $\mathcal{P}^{(k)}_d(p)$ from Davi Castro-Silva, *Quasirandom additive sets
and Cayley hypergraphs* (`arXiv:2305.03012v1`, Section 2.3), proved entirely under standard Lean
axioms:

1. **Quadratic residues and Paley $k$-graphs**: `quadraticResidues`, `card_quadraticResidues`,
   `paleyHypergraph`, `edgeDensity_paleyHypergraph`, and
   `paleyHypergraph_cutNorm_le_realGowersNorm`.
2. **Clique-Paley $k$-graphs $\mathcal{P}^{(k)}_d(p)$**: `cliquePaleyHypergraph`,
   `cliquePaleyHypergraph_cutNorm_pred_le`, `cliquePaleyHypergraph_cutNorm_pred_le_realGowersNorm`,
   `abs_edgeDensity_cliquePaleyHypergraph_sub_le`, and `cliquePaleyHypergraph_discrepancy_lower`,
   showing that $\mathcal{P}^{(k)}_d(p)$ is quasirandom of order $d - 1$ whenever
   $\|Q_p - \frac{1}{2}\|_{U^d} = o(1)$, while failing quasirandomness of order $d$.

## Main declarations

* `Papers.arxiv_2305_03012.quadraticResidues`,
  `Papers.arxiv_2305_03012.card_quadraticResidues`.
* `Papers.arxiv_2305_03012.paleyHypergraph`,
  `Papers.arxiv_2305_03012.edgeDensity_paleyHypergraph`,
  `Papers.arxiv_2305_03012.paleyHypergraph_cutNorm_le_realGowersNorm`.
* `Papers.arxiv_2305_03012.cliquePaleyHypergraph`,
  `Papers.arxiv_2305_03012.cliquePaleyHypergraph_cutNorm_pred_le`,
  `Papers.arxiv_2305_03012.cliquePaleyHypergraph_cutNorm_pred_le_realGowersNorm`,
  `Papers.arxiv_2305_03012.abs_edgeDensity_cliquePaleyHypergraph_sub_le`,
  `Papers.arxiv_2305_03012.cliquePaleyHypergraph_discrepancy_lower`.

## Source correspondence

* `prelim.tex` (`arXiv:2305.03012v1`,
  Section 2.3):
  * `Papers.arxiv_2305_03012.quadraticResidues`,
    `Papers.arxiv_2305_03012.card_quadraticResidues`.
  * `Papers.arxiv_2305_03012.paleyHypergraph`,
    `Papers.arxiv_2305_03012.edgeDensity_paleyHypergraph`,
    `Papers.arxiv_2305_03012.paleyHypergraph_cutNorm_le_realGowersNorm`.
  * `Papers.arxiv_2305_03012.cliquePaleyHypergraph`,
    `Papers.arxiv_2305_03012.cliquePaleyHypergraph_cutNorm_pred_le`,
    `Papers.arxiv_2305_03012.cliquePaleyHypergraph_cutNorm_pred_le_realGowersNorm`,
    `Papers.arxiv_2305_03012.abs_edgeDensity_cliquePaleyHypergraph_sub_le`,
    `Papers.arxiv_2305_03012.cliquePaleyHypergraph_discrepancy_lower`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03012

open Finset
open scoped BigOperators

section PaleyAndWitnesses

/-- Set of quadratic residues $Q_p = \{x \in \mathbb{Z}/p\mathbb{Z} \mid \exists y,\; x = y^2\}$. -/
def quadraticResidues (p : ℕ) : Set (ZMod p) :=
  {x : ZMod p | ∃ y : ZMod p, x = y ^ 2}

/-- Definitional unfolding of `quadraticResidues`. -/
lemma quadraticResidues_def (p : ℕ) :
    quadraticResidues p = {x : ZMod p | ∃ y : ZMod p, x = y ^ 2} := by rfl

/-- Membership characterization for `quadraticResidues`. -/
@[simp, grind =]
lemma mem_quadraticResidues_iff {p : ℕ} {x : ZMod p} :
    x ∈ quadraticResidues p ↔ ∃ y : ZMod p, x = y ^ 2 := by exact Iff.rfl

/-- Paley $k$-graph $\mathcal{P}^{(k)}(p) = \Gamma^{(k)}_{Q_p}$ on $\mathbb{Z}/p\mathbb{Z}$. -/
def paleyHypergraph (k p : ℕ) : Hypergraph.SymUniform k (ZMod p) :=
  cayleyHypergraph k (quadraticResidues p)

/-- Definitional unfolding of `paleyHypergraph`. -/
lemma paleyHypergraph_def (k p : ℕ) :
    paleyHypergraph k p = cayleyHypergraph k (quadraticResidues p) := by rfl

/-- Clique-Paley $k$-graph $\mathcal{P}^{(k)}_d(p)$ encoding $k$-cliques in $\mathcal{P}^{(d)}(p)$:
a $k$-tuple $(x_1, \dots, x_k) \in (\mathbb{Z}/p\mathbb{Z})^k$ is an edge iff
$\sum_{j \in B} x_j \in Q_p$ for every $d$-element subset $B \subseteq \{0, \dots, k - 1\}$. -/
def cliquePaleyHypergraph (k d p : ℕ) : Hypergraph.SymUniform k (ZMod p) where
  edgeSet := {x : Fin k → ZMod p |
    ∀ B : {B : Finset (Fin k) // B.card = d}, (∑ j : ↥B.1, x j.1) ∈ quadraticResidues p}
  isSymm' x hx σ B := by
    let B' : Finset (Fin k) := B.1.map σ.toEmbedding
    have hB' : B'.card = d := by rw [Finset.card_map, B.2]
    have hsum : (∑ j : ↥B.1, (x ∘ σ) j.1) = ∑ j : ↥B', x j.1 := by
      refine Fintype.sum_equiv
        { toFun j := ⟨σ j.1, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
          invFun j := ⟨σ.symm j.1, by
            rcases Finset.mem_map.mp j.2 with ⟨i, hi, hij⟩
            simpa [← hij] using hi⟩
          left_inv j := Subtype.ext (σ.symm_apply_apply j.1)
          right_inv j := Subtype.ext (σ.apply_symm_apply j.1) }
        _ _ fun _ ↦ rfl
    rw [hsum]
    exact hx ⟨B', hB'⟩

/-- Definitional unfolding of `cliquePaleyHypergraph`. -/
lemma cliquePaleyHypergraph_def (k d p : ℕ) :
    (cliquePaleyHypergraph k d p).edgeSet = {x : Fin k → ZMod p |
      ∀ B : {B : Finset (Fin k) // B.card = d}, (∑ j : ↥B.1, x j.1) ∈ quadraticResidues p} := by
  rfl

/-- Membership characterization for `cliquePaleyHypergraph`. -/
@[simp, grind =]
lemma mem_cliquePaleyHypergraph_edgeSet {k d p : ℕ} {x : Fin k → ZMod p} :
    x ∈ (cliquePaleyHypergraph k d p).edgeSet ↔
      ∀ B : {B : Finset (Fin k) // B.card = d}, (∑ j : ↥B.1, x j.1) ∈ quadraticResidues p := by
  exact Iff.rfl

/-- Cardinality of the set of quadratic residues modulo an odd prime $p \ne 2$:
$|Q_p| = (p + 1) / 2$. -/
theorem card_quadraticResidues (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.card (quadraticResidues p) = (p + 1) / 2 := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
  let Qfin : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p ↦ x ∈ quadraticResidues p
  have hcard_eq : Nat.card (quadraticResidues p) = Qfin.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset]
  rw [hcard_eq]
  let Qnz : Finset (ZMod p) := Qfin.erase 0
  have h0_mem : (0 : ZMod p) ∈ Qfin := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ 0, ⟨0, by ring⟩⟩
  have hQ_split : Qfin.card = Qnz.card + 1 :=
    (Finset.card_erase_add_one h0_mem).symm
  let sqMap : (ZMod p)ˣ → (ZMod p)ˣ := fun u ↦ u ^ 2
  have hQnz_eq : Qnz.card = #(Finset.univ.image sqMap) := by
    refine Finset.card_bij (fun x hx ↦ Units.mk0 x (Finset.mem_erase.mp hx).1) ?_ ?_ ?_
    · intro x hx
      have hmem := Finset.mem_erase.mp hx
      have hne : x ≠ 0 := hmem.1
      obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hmem.2).2
      have hy0 : y ≠ 0 := by
        rintro rfl
        have h0z : (0 : ZMod p) ^ 2 = 0 := by ring
        rw [h0z] at hy
        exact hne hy
      refine Finset.mem_image.mpr ⟨Units.mk0 y hy0, Finset.mem_univ _, ?_⟩
      ext
      simp [sqMap, hy]
    · intro x₁ _ x₂ _ h
      exact congrArg Units.val h
    · intro u hu
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
      refine ⟨(v : ZMod p) ^ 2, Finset.mem_erase.mpr ⟨(v ^ 2).ne_zero, ?_⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, rfl⟩⟩
      · ext; simp [sqMap]
  have himg_card : #(Finset.univ.image sqMap) * 2 = p - 1 := by
    have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
    have hfib : ∀ w ∈ Finset.univ.image sqMap,
        #(Finset.univ.filter fun u : (ZMod p)ˣ ↦ sqMap u = w) = 2 := by
      intro w hw
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
      have hset : (Finset.univ.filter fun u : (ZMod p)ˣ ↦ sqMap u = sqMap v) = {v, -v} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, sqMap]
        constructor
        · intro h
          have hval : (u : ZMod p) ^ 2 = (v : ZMod p) ^ 2 := congrArg Units.val h
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hval with h1 | h2
          · exact Or.inl (Units.ext h1)
          · exact Or.inr (Units.ext h2)
        · rintro (rfl | rfl) <;> simp
      have hne : v ≠ -v := by
        intro h
        have hval : (v : ZMod p) = -(v : ZMod p) := congrArg Units.val h
        have h2 : (2 : ZMod p) * (v : ZMod p) = 0 := by
          calc
            (2 : ZMod p) * (v : ZMod p) = (v : ZMod p) + (v : ZMod p) := by ring
            _ = 0 := eq_neg_iff_add_eq_zero.mp hval
        have hv0 : (v : ZMod p) = 0 :=
          (mul_eq_zero.mp h2).resolve_left (by
            intro h2z
            have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
            have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
            have hp2' := hp_prime.two_le
            omega)
        exact v.ne_zero hv0
      rw [hset, Finset.card_pair hne]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := sqMap) (s := Finset.univ)
      (t := Finset.univ.image sqMap) (fun u _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ u))
    rw [Finset.card_univ, hcard_u, Finset.sum_congr rfl hfib, Finset.sum_const,
      nsmul_eq_mul] at hsum
    exact hsum.symm
  rcases hp_odd with ⟨m, rfl⟩
  omega

/-- Edge density of the Paley $k$-graph modulo an odd prime $p \ne 2$: for $k \ge 1$,
$d(\mathcal{P}^{(k)}(p)) = \frac{(p + 1)/2}{p}$. -/
theorem edgeDensity_paleyHypergraph {k p : ℕ} (hk : 1 ≤ k) [Fact p.Prime] (hp2 : p ≠ 2) :
    (paleyHypergraph k p).edgeDensity = (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) := by
  rw [paleyHypergraph_def, edgeDensity_cayleyHypergraph hk, setDensity_def,
    card_quadraticResidues p hp2, ZMod.card]

/-- Paley hypergraph cut-to-octahedral-to-$U^k$ comparison: for $k \ge 2$ and nonzero $p$,
$\|\mathcal{P}^{(k)} - \frac{1}{2}\|_{\square^k_{k-1}} \le
 \|\mathcal{P}^{(k)} - \frac{1}{2}\|_{\mathrm{oct}^k} =
 \|Q_p - \frac{1}{2}\|_{U^k}$. -/
theorem paleyHypergraph_cutNorm_le_realGowersNorm {k p : ℕ} (hk : 2 ≤ k) [NeZero p] :
    Hypergraph.cutNorm (k - 1) (fun x ↦ (paleyHypergraph k p).indicator x - 1 / 2) ≤
      Hypergraph.octNorm (fun x ↦ (paleyHypergraph k p).indicator x - 1 / 2) ∧
      Hypergraph.octNorm (fun x ↦ (paleyHypergraph k p).indicator x - 1 / 2) =
        realGowersNorm k
          (fun z : ZMod p ↦ setIndicator (quadraticResidues p) z - 1 / 2) := by
  have hfun : (fun x : Fin k → ZMod p ↦ (paleyHypergraph k p).indicator x - 1 / 2) =
      cayleyWeight k
        (fun z : ZMod p ↦ setIndicator (quadraticResidues p) z - 1 / 2) := by
    ext x
    rw [paleyHypergraph_def, indicator_cayleyHypergraph, cayleyWeight_def, cayleyWeight_def]
  rw [hfun]
  exact ⟨Hypergraph.cutNorm_pred_le_octNorm hk _, octNorm_cayleyWeight (by omega) _⟩

private lemma paleyHypergraph_indicator_subtuple {k d p : ℕ} {B : Finset (Fin k)} (α : Fin d ≃ ↥B)
    (x : Fin k → ZMod p) :
    (paleyHypergraph d p).indicator (fun i : Fin d ↦ x (α i).1) =
      setIndicator (quadraticResidues p) (∑ j : ↥B, x j.1) := by
  rw [paleyHypergraph_def, indicator_cayleyHypergraph, cayleyWeight_def, sumOp_def]
  congr 1
  exact Fintype.sum_equiv α (fun i ↦ x (α i).1) (fun j ↦ x j.1) fun _ ↦ rfl

private lemma cutNorm_paley_step_le {k d p : ℕ} [NeZero p]
    {S : Finset {B : Finset (Fin k) // B.card = d}}
    {B₀ : {B : Finset (Fin k) // B.card = d}} (hB₀ : B₀ ∉ S) :
    Hypergraph.cutNorm (d - 1)
        (fun x : Fin k → ZMod p ↦
          (setIndicator (quadraticResidues p) (∑ j : ↥B₀.1, x j.1) - 1 / 2) *
            ∏ B ∈ S, setIndicator (quadraticResidues p) (∑ j : ↥B.1, x j.1)) ≤
      Hypergraph.cutNorm (d - 1) (fun y ↦ (paleyHypergraph d p).indicator y - 1 / 2) := by
  classical
  rw [Hypergraph.cutNorm_le_iff]
  intro T
  let α₀ : Fin d ≃ ↥B₀.1 := (B₀.1.equivFin.trans (Fin.castOrderIso B₀.2).toEquiv).symm
  let eSplit : (Fin k → ZMod p) ≃ (Fin d → ZMod p) × (↥(Finset.univ \ B₀.1) → ZMod p) :=
    { toFun x := (fun i ↦ x (α₀ i).1, fun w ↦ x w.1)
      invFun q j :=
        if hj : j ∈ B₀.1 then q.1 (α₀.symm ⟨j, hj⟩)
        else q.2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
      left_inv x := by
        ext j
        by_cases hj : j ∈ B₀.1 <;> simp [hj]
      right_inv q := by
        ext i
        · simp [(α₀ i).2]
        · have hi : i.1 ∉ B₀.1 := (Finset.mem_sdiff.mp i.2).2
          simp [hi] }
  let g : (Fin d → ZMod p) → ℝ := fun y ↦ (paleyHypergraph d p).indicator y - 1 / 2
  have hg_eq (y : Fin d → ZMod p) (z : ↥(Finset.univ \ B₀.1) → ZMod p) :
      setIndicator (quadraticResidues p)
          (∑ j : ↥B₀.1, eSplit.symm (y, z) j.1) - 1 / 2 = g y := by
    rw [← paleyHypergraph_indicator_subtuple α₀ (eSplit.symm (y, z))]
    have hy : (fun i : Fin d ↦ eSplit.symm (y, z) (α₀ i).1) = y := by
      ext i
      have hi : (α₀ i).1 ∈ B₀.1 := (α₀ i).2
      dsimp only [eSplit, Equiv.coe_fn_symm_mk]
      rw [dite_eq_left hi]
      simp
    rw [hy]
  have hexp_split :
      (𝔼 x : Fin k → ZMod p,
          ((setIndicator (quadraticResidues p) (∑ j : ↥B₀.1, x j.1) - 1 / 2) *
            ∏ B ∈ S, setIndicator (quadraticResidues p) (∑ j : ↥B.1, x j.1)) *
          ∏ C : {C : Finset (Fin k) // C.card = d - 1},
            if (fun j : ↥C.1 ↦ x j.1) ∈ T C then (1 : ℝ) else 0) =
        𝔼 z : ↥(Finset.univ \ B₀.1) → ZMod p,
          𝔼 y : Fin d → ZMod p,
            g y * ((∏ B ∈ S, setIndicator (quadraticResidues p)
                (∑ j : ↥B.1, eSplit.symm (y, z) j.1)) *
              ∏ C : {C : Finset (Fin k) // C.card = d - 1},
                if (fun j : ↥C.1 ↦ eSplit.symm (y, z) j.1) ∈ T C then (1 : ℝ) else 0) := by
    rw [← Fintype.expect_equiv eSplit.symm
      (fun q ↦ ((setIndicator (quadraticResidues p)
          (∑ j : ↥B₀.1, eSplit.symm q j.1) - 1 / 2) *
        ∏ B ∈ S, setIndicator (quadraticResidues p)
          (∑ j : ↥B.1, eSplit.symm q j.1)) *
        ∏ C : {C : Finset (Fin k) // C.card = d - 1},
          if (fun j : ↥C.1 ↦ eSplit.symm q j.1) ∈ T C then (1 : ℝ) else 0)
      _ (fun _ ↦ rfl), ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
    refine Finset.expect_congr rfl fun z _ ↦ Finset.expect_congr rfl fun y _ ↦ ?_
    rw [hg_eq y z, mul_assoc]
  rw [hexp_split]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_)
  let ι := ↥S ⊕ {C : Finset (Fin k) // C.card = d - 1}
  let supp : ι → Finset (Fin k)
    | Sum.inl B => B.1.1
    | Sum.inr C => C.1
  have hsupp (a : ι) : #(B₀.1 ∩ supp a) ≤ d - 1 := by
    rcases a with B | C
    · dsimp only [supp]
      have hssub : B₀.1 ∩ B.1.1 ⊂ B₀.1 := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left, fun heq ↦ hB₀ ?_⟩
        have hsub : B₀.1 ⊆ B.1.1 := Finset.inter_eq_left.mp heq
        have hB_eq : B₀ = B.1 :=
          Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [B.1.2, B₀.2]))
        exact hB_eq ▸ B.2
      have hlt : #(B₀.1 ∩ B.1.1) < d := (Finset.card_lt_card hssub).trans_eq B₀.2
      omega
    · exact (Finset.card_le_card Finset.inter_subset_right).trans_eq C.2
  have hcover (a : ι) : ∃ D : {D : Finset (Fin d) // D.card = d - 1},
      ∀ (j : ↥(supp a)) (hj : j.1 ∈ B₀.1), α₀.symm ⟨j.1, hj⟩ ∈ D.1 := by
    let I₀ : Finset (Fin d) :=
      (B₀.1 ∩ supp a).attach.image fun v ↦ α₀.symm ⟨v.1, (Finset.mem_inter.mp v.2).1⟩
    have hI₀ : #I₀ ≤ d - 1 :=
      Finset.card_image_le.trans (by rw [Finset.card_attach]; exact hsupp a)
    obtain ⟨D₀, hID, _, hDc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ I₀) hI₀
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    exact ⟨⟨D₀, hDc⟩, fun j hj ↦ hID (Finset.mem_image.mpr
      ⟨⟨j.1, Finset.mem_inter.mpr ⟨hj, j.2⟩⟩, Finset.mem_attach _ _, rfl⟩)⟩
  choose D_of hD_of using hcover
  let F : ∀ a : ι, (↥(supp a) → ZMod p) → ℝ
    | Sum.inl B, v => setIndicator (quadraticResidues p) (∑ j : ↥B.1.1, v j)
    | Sum.inr C, v => if v ∈ T C then 1 else 0
  have hF_icc (a : ι) (v : ↥(supp a) → ZMod p) : F a v ∈ Set.Icc 0 1 := by
    rcases a with B | C
    · exact ⟨setIndicator_nonneg _ _, setIndicator_le_one _ _⟩
    · dsimp only [F]; split_ifs <;> constructor <;> norm_num
  let u : ∀ D : {D : Finset (Fin d) // D.card = d - 1}, (↥D.1 → ZMod p) → ℝ := fun D w ↦
    ∏ a ∈ Finset.univ.filter (fun a : ι ↦ D_of a = D),
      if ha : D_of a = D then
        F a (fun j : ↥(supp a) ↦
          if hj : j.1 ∈ B₀.1 then w ⟨α₀.symm ⟨j.1, hj⟩, ha ▸ hD_of a j hj⟩
          else z ⟨j.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j.1, hj⟩⟩)
      else 1
  have hu_icc : ∀ D w, u D w ∈ Set.Icc 0 1 := fun D w ↦ by
    dsimp only [u]
    refine ⟨Finset.prod_nonneg fun a _ ↦ ?_, Finset.prod_le_one₀ (fun a _ ↦ ?_) fun a _ ↦ ?_⟩
    · split_ifs <;> [exact (hF_icc a _).1; norm_num]
    · split_ifs <;> [exact (hF_icc a _).1; norm_num]
    · split_ifs <;> [exact (hF_icc a _).2; norm_num]
  have hprod_eq (y : Fin d → ZMod p) :
      (∏ B ∈ S, setIndicator (quadraticResidues p)
          (∑ j : ↥B.1, eSplit.symm (y, z) j.1)) *
        (∏ C : {C : Finset (Fin k) // C.card = d - 1},
          if (fun j : ↥C.1 ↦ eSplit.symm (y, z) j.1) ∈ T C then (1 : ℝ) else 0) =
        ∏ D : {D : Finset (Fin d) // D.card = d - 1}, u D (fun i ↦ y i.1) := by
    have hlhs :
        (∏ B ∈ S, setIndicator (quadraticResidues p)
            (∑ j : ↥B.1, eSplit.symm (y, z) j.1)) *
          (∏ C : {C : Finset (Fin k) // C.card = d - 1},
            if (fun j : ↥C.1 ↦ eSplit.symm (y, z) j.1) ∈ T C then (1 : ℝ) else 0) =
          ∏ a : ι, F a (fun j : ↥(supp a) ↦ eSplit.symm (y, z) j.1) := by
      rw [Fintype.prod_sum_type]
      congr 1
      exact (Finset.prod_coe_sort S fun B ↦
        setIndicator (quadraticResidues p)
          (∑ j : ↥B.1, eSplit.symm (y, z) j.1)).symm
    rw [hlhs]
    have hfib := Finset.prod_fiberwise (s := (Finset.univ : Finset ι)) (g := D_of)
      (f := fun a : ι ↦ F a (fun j : ↥(supp a) ↦ eSplit.symm (y, z) j.1))
    rw [← hfib]
    refine Finset.prod_congr rfl fun D _ ↦ ?_
    dsimp only [u]
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    have haD : D_of a = D := (Finset.mem_filter.mp ha).2
    rw [dite_eq_left haD]
    rfl
  simp_rw [hprod_eq]
  exact Hypergraph.abs_expect_mul_prod_Icc_zero_one_le_cutNorm (d - 1) g u hu_icc

/-- Clique-Paley $(d - 1)$-cut norm upper bound: for any $k, d$ and nonzero $p$,
$\|\mathcal{P}^{(k)}_d - 2^{-\binom{k}{d}}\|_{\square^k_{d-1}} \le
\binom{k}{d}\,\|\mathcal{P}^{(d)} - \frac{1}{2}\|_{\square^d_{d-1}}$. -/
theorem cliquePaleyHypergraph_cutNorm_pred_le (k d p : ℕ) [NeZero p] :
    Hypergraph.cutNorm (d - 1)
        (fun x ↦ (cliquePaleyHypergraph k d p).indicator x - (2 : ℝ) ^ (-(k.choose d : ℝ))) ≤
      (k.choose d : ℝ) *
        Hypergraph.cutNorm (d - 1) (fun y ↦ (paleyHypergraph d p).indicator y - 1 / 2) := by
  classical
  let P : {B : Finset (Fin k) // B.card = d} → (Fin k → ZMod p) → ℝ := fun B x ↦
    setIndicator (quadraticResidues p) (∑ j : ↥B.1, x j.1)
  let g : (Fin d → ZMod p) → ℝ := fun y ↦ (paleyHypergraph d p).indicator y - 1 / 2
  have hind (S : Finset {B : Finset (Fin k) // B.card = d}) :
      Hypergraph.cutNorm (d - 1) (fun x : Fin k → ZMod p ↦ (∏ B ∈ S, P B x) - (1 / 2 : ℝ) ^ #S) ≤
        (#S : ℝ) * Hypergraph.cutNorm (d - 1) g := by
    refine Finset.induction_on S ?_ ?_
    · simp only [Finset.prod_empty, Finset.card_empty, pow_zero, sub_self, Nat.cast_zero, zero_mul]
      exact (Hypergraph.cutNorm_zero (d - 1)).le
    · intro B₀ S hB₀ ih
      let f₁ : (Fin k → ZMod p) → ℝ := fun x ↦ (P B₀ x - 1 / 2) * ∏ B ∈ S, P B x
      let f₂ : (Fin k → ZMod p) → ℝ := fun x ↦ (∏ B ∈ S, P B x) - (1 / 2 : ℝ) ^ #S
      have hsplit :
          (fun x : Fin k → ZMod p ↦ (∏ B ∈ insert B₀ S, P B x) - (1 / 2 : ℝ) ^ #(insert B₀ S)) =
            f₁ + (1 / 2 : ℝ) • f₂ := by
        ext x
        rw [Finset.prod_insert hB₀, Finset.card_insert_of_notMem hB₀, pow_succ', Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        dsimp only [f₁, f₂]
        ring
      rw [hsplit, Finset.card_insert_of_notMem hB₀, Nat.cast_add, Nat.cast_one]
      have h1 : Hypergraph.cutNorm (d - 1) f₁ ≤ Hypergraph.cutNorm (d - 1) g :=
        cutNorm_paley_step_le hB₀
      have h2 : Hypergraph.cutNorm (d - 1) ((1 / 2 : ℝ) • f₂) ≤
          (#S : ℝ) * Hypergraph.cutNorm (d - 1) g := by
        rw [Hypergraph.cutNorm_smul]
        have hle1 : |(1 / 2 : ℝ)| * Hypergraph.cutNorm (d - 1) f₂ ≤
            1 * Hypergraph.cutNorm (d - 1) f₂ :=
          mul_le_mul_of_nonneg_right (by norm_num) (Hypergraph.cutNorm_nonneg _ _)
        rw [one_mul] at hle1
        exact hle1.trans ih
      calc
        Hypergraph.cutNorm (d - 1) (f₁ + (1 / 2 : ℝ) • f₂)
            ≤ Hypergraph.cutNorm (d - 1) f₁ + Hypergraph.cutNorm (d - 1) ((1 / 2 : ℝ) • f₂) :=
              Hypergraph.cutNorm_add_le _ _ _
        _ ≤ Hypergraph.cutNorm (d - 1) g + (#S : ℝ) * Hypergraph.cutNorm (d - 1) g :=
              add_le_add h1 h2
        _ = ((#S : ℝ) + 1) * Hypergraph.cutNorm (d - 1) g := by ring
  have hcard : #(Finset.univ : Finset {B : Finset (Fin k) // B.card = d}) = k.choose d := by
    let heqv : {B : Finset (Fin k) // B.card = d} ≃
        ↥((Finset.univ : Finset (Fin k)).powersetCard d) :=
      ⟨fun B ↦ ⟨B.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B.1, B.2⟩⟩,
       fun B ↦ ⟨B.1, (Finset.mem_powersetCard.mp B.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Finset.card_univ, Fintype.card_congr heqv, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hpow : (1 / 2 : ℝ) ^ (k.choose d) = (2 : ℝ) ^ (-(k.choose d : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, one_div]
  have hprod_univ (x : Fin k → ZMod p) :
      (∏ B : {B : Finset (Fin k) // B.card = d}, P B x) =
        (cliquePaleyHypergraph k d p).indicator x := by
    by_cases hx : x ∈ (cliquePaleyHypergraph k d p).edgeSet
    · rw [Hypergraph.SymUniform.indicator_of_mem hx]
      exact Finset.prod_eq_one fun B _ ↦
        setIndicator_of_mem (mem_cliquePaleyHypergraph_edgeSet.mp hx B)
    · rw [Hypergraph.SymUniform.indicator_of_notMem hx]
      have hex : ∃ B : {B : Finset (Fin k) // B.card = d},
          (∑ j : ↥B.1, x j.1) ∉ quadraticResidues p := by
        by_contra hall
        push Not at hall
        exact hx (mem_cliquePaleyHypergraph_edgeSet.mpr hall)
      obtain ⟨B₀, hB₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ B₀) (setIndicator_of_notMem hB₀)
  have hmain := hind Finset.univ
  simpa only [hcard, hpow, hprod_univ] using hmain

/-- Clique-Paley $(d - 1)$-cut norm bound via the $U^d$ Gowers uniformity norm: for $d \ge 2$ and
nonzero $p$,
$\|\mathcal{P}^{(k)}_d - 2^{-\binom{k}{d}}\|_{\square^k_{d-1}} \le
\binom{k}{d}\,\|Q_p - \frac{1}{2}\|_{U^d}$. -/
theorem cliquePaleyHypergraph_cutNorm_pred_le_realGowersNorm {k d p : ℕ} (hd : 2 ≤ d) [NeZero p] :
    Hypergraph.cutNorm (d - 1)
        (fun x ↦ (cliquePaleyHypergraph k d p).indicator x - (2 : ℝ) ^ (-(k.choose d : ℝ))) ≤
      (k.choose d : ℝ) * realGowersNorm d
        (fun z : ZMod p ↦ setIndicator (quadraticResidues p) z - 1 / 2) := by
  have hpaley := paleyHypergraph_cutNorm_le_realGowersNorm (p := p) hd
  exact (cliquePaleyHypergraph_cutNorm_pred_le k d p).trans
    (mul_le_mul_of_nonneg_left (hpaley.1.trans_eq hpaley.2) (Nat.cast_nonneg _))

/-- Edge density bound for the clique-Paley $k$-graph: for $d \ge 2$ and nonzero $p$,
$\big|d(\mathcal{P}^{(k)}_d(p)) - 2^{-\binom{k}{d}}\big| \le
 \binom{k}{d}\,\|Q_p - \frac{1}{2}\|_{U^d}$. -/
theorem abs_edgeDensity_cliquePaleyHypergraph_sub_le {k d p : ℕ} (hd : 2 ≤ d) [NeZero p] :
    |(cliquePaleyHypergraph k d p).edgeDensity - (2 : ℝ) ^ (-(k.choose d : ℝ))| ≤
      (k.choose d : ℝ) * realGowersNorm d
        (fun z : ZMod p ↦ setIndicator (quadraticResidues p) z - 1 / 2) := by
  have hne : Nonempty (Fin k → ZMod p) := ⟨fun _ ↦ 0⟩
  have hle := Hypergraph.le_cutNorm (d - 1)
    (fun x : Fin k → ZMod p ↦
      (cliquePaleyHypergraph k d p).indicator x - (2 : ℝ) ^ (-(k.choose d : ℝ)))
    (fun _ ↦ Set.univ)
  simp only [Set.mem_univ, ↓reduceIte, Finset.prod_const_one, mul_one] at hle
  rw [Finset.expect_sub_distrib, ← Hypergraph.SymUniform.edgeDensity_eq_expect_indicator,
    Fintype.expect_const] at hle
  exact hle.trans (cliquePaleyHypergraph_cutNorm_pred_le_realGowersNorm hd)

/-- Clique-Paley $d$-cut norm lower bound: for any $k, d$ and nonzero $p$, testing against the
$d$-clique indicators of $\mathcal{P}^{(d)}(p)$ yields
$d(\mathcal{P}^{(k)}_d(p))\,(1 - 2^{-\binom{k}{d}}) \le
 \|\mathcal{P}^{(k)}_d(p) - 2^{-\binom{k}{d}}\|_{\square^k_d}$. -/
theorem cliquePaleyHypergraph_discrepancy_lower (k d p : ℕ) [NeZero p] :
    (cliquePaleyHypergraph k d p).edgeDensity * (1 - (2 : ℝ) ^ (-(k.choose d : ℝ))) ≤
      Hypergraph.cutNorm d
        (fun x ↦ (cliquePaleyHypergraph k d p).indicator x - (2 : ℝ) ^ (-(k.choose d : ℝ))) := by
  classical
  have hne : Nonempty (Fin k → ZMod p) := ⟨fun _ ↦ 0⟩
  let c : ℝ := (2 : ℝ) ^ (-(k.choose d : ℝ))
  let S : ∀ B : {B : Finset (Fin k) // B.card = d}, Set (↥B.1 → ZMod p) :=
    fun B ↦ {z : ↥B.1 → ZMod p | (∑ j : ↥B.1, z j) ∈ quadraticResidues p}
  have hprod (x : Fin k → ZMod p) :
      (∏ B : {B : Finset (Fin k) // B.card = d},
          if (fun j : ↥B.1 ↦ x j.1) ∈ S B then (1 : ℝ) else 0) =
        (cliquePaleyHypergraph k d p).indicator x := by
    by_cases hx : x ∈ (cliquePaleyHypergraph k d p).edgeSet
    · rw [Hypergraph.SymUniform.indicator_of_mem hx]
      refine Finset.prod_eq_one fun B _ ↦ ?_
      have hB : (fun j : ↥B.1 ↦ x j.1) ∈ S B := mem_cliquePaleyHypergraph_edgeSet.mp hx B
      exact ite_eq_left_iff.mpr fun hn ↦ absurd hB hn
    · rw [Hypergraph.SymUniform.indicator_of_notMem hx]
      have hex : ∃ B : {B : Finset (Fin k) // B.card = d},
          (fun j : ↥B.1 ↦ x j.1) ∉ S B := by
        by_contra hall
        push Not at hall
        exact hx (mem_cliquePaleyHypergraph_edgeSet.mpr fun B ↦ hall B)
      obtain ⟨B₀, hB₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ B₀) (ite_eq_right_iff.mpr fun hp ↦ absurd hp hB₀)
  have hle := Hypergraph.le_cutNorm d
    (fun x ↦ (cliquePaleyHypergraph k d p).indicator x - c) S
  simp_rw [hprod] at hle
  have hpt (x : Fin k → ZMod p) :
      ((cliquePaleyHypergraph k d p).indicator x - c) *
        (cliquePaleyHypergraph k d p).indicator x =
      (cliquePaleyHypergraph k d p).indicator x * (1 - c) := by
    by_cases hx : x ∈ (cliquePaleyHypergraph k d p).edgeSet
    · rw [Hypergraph.SymUniform.indicator_of_mem hx]; ring
    · rw [Hypergraph.SymUniform.indicator_of_notMem hx]; ring
  simp_rw [hpt] at hle
  rw [← Finset.expect_mul, ← Hypergraph.SymUniform.edgeDensity_eq_expect_indicator] at hle
  exact (le_abs_self _).trans hle

end PaleyAndWitnesses

end Papers.arxiv_2305_03012
