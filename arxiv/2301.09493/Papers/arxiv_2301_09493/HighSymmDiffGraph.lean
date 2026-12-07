module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Dallard, Vadim Lozin, Martin
   Milanič, Kenny Štorgel, Viktor Zamaraev, "Functionality of box intersection graphs",
   arXiv:2301.09493, https://arxiv.org/abs/2301.09493v2, DOI:
   https://doi.org/10.1007/s00025-023-02075-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxIntersection.Functionality
public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import Papers.arxiv_2301_09493.ABCGraph

/-!
# Constructive High-Symmetric-Difference Subgraphs of ABC Graphs

The explicit constructive family $G_k$ (`Papers.arxiv_2301_09493.highSymmDiffGraph`) of
induced subgraphs of ABC graphs with pairwise vertex symmetric difference at least $k$, together
with the Manhattan distance lower bound on the grid coordinates `(bxNat, byNat)`, the induced
embedding into `Papers.arxiv_2301_09493.modelABCGraph`, and the resulting unboundedness of the
symmetric difference parameter for `Papers.arxiv_2301_09493.abcGraphClass`.

## Main declarations

- **Grid coordinates & fibers of $B$**: `Papers.arxiv_2301_09493.bxNat`,
  `Papers.arxiv_2301_09493.bxNat_def`, `Papers.arxiv_2301_09493.byNat`,
  `Papers.arxiv_2301_09493.byNat_def`, `Papers.arxiv_2301_09493.finCubeEquiv`,
  `Papers.arxiv_2301_09493.finCubeEquiv_def`, `Papers.arxiv_2301_09493.finCubeEquiv_val`,
  `Papers.arxiv_2301_09493.bxFiberEquiv`, `Papers.arxiv_2301_09493.bxFiberEquiv_fst_val`,
  `Papers.arxiv_2301_09493.bxFiberEquiv_snd`, `Papers.arxiv_2301_09493.byFiberEquiv`,
  `Papers.arxiv_2301_09493.byFiberEquiv_fst_val`, `Papers.arxiv_2301_09493.byFiberEquiv_snd`,
  `Papers.arxiv_2301_09493.bxNat_lt`, `Papers.arxiv_2301_09493.byNat_lt`,
  `Papers.arxiv_2301_09493.card_filter_bxNat_eq`,
  `Papers.arxiv_2301_09493.card_filter_byNat_eq`,
  `Papers.arxiv_2301_09493.le_natAbs_sub_bxNat_add_byNat`.
- **Constructive family $G_k$ & unbounded symmetric difference**:
  `Papers.arxiv_2301_09493.highSymmDiffGraph`,
  `Papers.arxiv_2301_09493.highSymmDiffGraph_def`,
  `Papers.arxiv_2301_09493.le_vertexSymmDiff_highSymmDiffGraph`,
  `Papers.arxiv_2301_09493.le_symmDiffParam_highSymmDiffGraph`,
  `Papers.arxiv_2301_09493.bxOrderEquiv`, `Papers.arxiv_2301_09493.bxOrderEquiv_def`,
  `Papers.arxiv_2301_09493.bxOrderEquiv_val`, `Papers.arxiv_2301_09493.byOrderEquiv`,
  `Papers.arxiv_2301_09493.byOrderEquiv_def`, `Papers.arxiv_2301_09493.byOrderEquiv_val`,
  `Papers.arxiv_2301_09493.highSymmDiffPerm`, `Papers.arxiv_2301_09493.highSymmDiffPerm_def`,
  `Papers.arxiv_2301_09493.highSymmDiffEmbedding`,
  `Papers.arxiv_2301_09493.highSymmDiffEmbedding_inr_inl`,
  `Papers.arxiv_2301_09493.le_symmDiffParam_modelABCGraph_highSymmDiffPerm`,
  `Papers.arxiv_2301_09493.hasUnboundedSymmDiff_abcGraphClass`.

## Source correspondence

Formalizes Theorem 5.2 (, lines 342–529) of Clément Dallard, Vadim
Lozin, Martin Milanič, Kenny Štorgel, and Viktor Zamaraev, *Functionality of box intersection
graphs* (`arXiv:2301.09493v2`, `main.tex`):
- Grid coordinates, fiber counts, and Manhattan separation: `Papers.arxiv_2301_09493.bxNat`,
  `Papers.arxiv_2301_09493.byNat`, `Papers.arxiv_2301_09493.card_filter_bxNat_eq`,
  `Papers.arxiv_2301_09493.card_filter_byNat_eq`,
  `Papers.arxiv_2301_09493.le_natAbs_sub_bxNat_add_byNat`.
- Graph $G_k$ and symmetric difference bound: `Papers.arxiv_2301_09493.highSymmDiffGraph`,
  `Papers.arxiv_2301_09493.le_vertexSymmDiff_highSymmDiffGraph`,
  `Papers.arxiv_2301_09493.le_symmDiffParam_highSymmDiffGraph`.
- Induced embedding into an ABC graph and Theorem 5.2: `Papers.arxiv_2301_09493.bxOrderEquiv`,
  `Papers.arxiv_2301_09493.byOrderEquiv`, `Papers.arxiv_2301_09493.highSymmDiffPerm`,
  `Papers.arxiv_2301_09493.highSymmDiffEmbedding`,
  `Papers.arxiv_2301_09493.le_symmDiffParam_modelABCGraph_highSymmDiffPerm`,
  `Papers.arxiv_2301_09493.hasUnboundedSymmDiff_abcGraphClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_09493

open SimpleGraph PaperLib.SimpleGraph
open scoped Finset

section HighSymmDiff

/-- Zero-indexed first grid coordinate $b_x - 1 = i k^2 + p k + (k - 1 - q)$ of a vertex
`(i, j, p, q)` in the middle clique $B$ of $G_k$. -/
@[expose] def bxNat (k : ℕ) (b : Fin k × Fin k × Fin k × Fin k) : ℕ :=
  b.1.1 * k ^ 2 + b.2.2.1.1 * k + (k - 1 - b.2.2.2.1)
lemma bxNat_def (k : ℕ) (b : Fin k × Fin k × Fin k × Fin k) :
    bxNat k b = b.1.1 * k ^ 2 + b.2.2.1.1 * k + (k - 1 - b.2.2.2.1) := rfl

/-- Zero-indexed second grid coordinate $b_y - 1 = j k^2 + q k + p$ of a vertex `(i, j, p, q)` in
the middle clique $B$ of $G_k$. -/
@[expose] def byNat (k : ℕ) (b : Fin k × Fin k × Fin k × Fin k) : ℕ :=
  b.2.1.1 * k ^ 2 + b.2.2.2.1 * k + b.2.2.1.1
lemma byNat_def (k : ℕ) (b : Fin k × Fin k × Fin k × Fin k) :
    byNat k b = b.2.1.1 * k ^ 2 + b.2.2.2.1 * k + b.2.2.1.1 := rfl

/-- Base-`k` equivalence `(Fin k × Fin k × Fin k) ≃ Fin (k ^ 3)` mapping `(x, y, z)` to
`x * k ^ 2 + y * k + z`. -/
@[expose] def finCubeEquiv (k : ℕ) : (Fin k × Fin k × Fin k) ≃ Fin (k ^ 3) :=
  ((Equiv.prodAssoc (Fin k) (Fin k) (Fin k)).symm.trans
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin k)))).trans
    (finProdFinEquiv.trans (finCongr (by ring)))
lemma finCubeEquiv_def (k : ℕ) :
    finCubeEquiv k = ((Equiv.prodAssoc (Fin k) (Fin k) (Fin k)).symm.trans
      (Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin k)))).trans
      (finProdFinEquiv.trans (finCongr (by ring))) := rfl
lemma finCubeEquiv_val (k : ℕ) (t : Fin k × Fin k × Fin k) :
    (finCubeEquiv k t).1 = t.1.1 * k ^ 2 + t.2.1.1 * k + t.2.2.1 := by
  change t.2.2.1 + k * (t.2.1.1 + k * t.1.1) = t.1.1 * k ^ 2 + t.2.1.1 * k + t.2.2.1
  ring

/-- Fiber decomposition `(Fin k × Fin k × Fin k × Fin k) ≃ Fin (k ^ 3) × Fin k` of $B$ into
`bxNat` columns of size `k`, with fiber coordinate `j`. -/
@[expose] def bxFiberEquiv (k : ℕ) : (Fin k × Fin k × Fin k × Fin k) ≃ Fin (k ^ 3) × Fin k :=
  ({ toFun := fun ⟨i, j, p, q⟩ ↦ ((i, p, Fin.revPerm q), j)
     invFun := fun ⟨⟨i, p, r⟩, j⟩ ↦ (i, j, p, Fin.revPerm.symm r)
     left_inv := fun ⟨_, _, _, _⟩ ↦ by simp
     right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ by simp } :
    (Fin k × Fin k × Fin k × Fin k) ≃ (Fin k × Fin k × Fin k) × Fin k).trans
    (Equiv.prodCongr (finCubeEquiv k) (Equiv.refl (Fin k)))
lemma bxFiberEquiv_fst_val (k : ℕ) (b : Fin k × Fin k × Fin k × Fin k) :
    (bxFiberEquiv k b).1.1 = bxNat k b := by
  rcases b with ⟨i, j, p, q⟩
  change (finCubeEquiv k (i, p, Fin.revPerm q)).1 = bxNat k (i, j, p, q)
  rw [finCubeEquiv_val, Fin.revPerm_apply, Fin.val_rev, bxNat_def]
  dsimp only
  have := q.isLt
  omega
lemma bxFiberEquiv_snd (k : ℕ) (b : Fin k × Fin k × Fin k × Fin k) :
    (bxFiberEquiv k b).2 = b.2.1 := rfl

/-- Fiber decomposition `(Fin k × Fin k × Fin k × Fin k) ≃ Fin (k ^ 3) × Fin k` of $B$ into
`byNat` rows of size `k`, with fiber coordinate `i`. -/
@[expose] def byFiberEquiv (k : ℕ) : (Fin k × Fin k × Fin k × Fin k) ≃ Fin (k ^ 3) × Fin k :=
  ({ toFun := fun ⟨i, j, p, q⟩ ↦ ((j, q, p), i)
     invFun := fun ⟨⟨j, q, p⟩, i⟩ ↦ (i, j, p, q)
     left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
     right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl } :
    (Fin k × Fin k × Fin k × Fin k) ≃ (Fin k × Fin k × Fin k) × Fin k).trans
    (Equiv.prodCongr (finCubeEquiv k) (Equiv.refl (Fin k)))
lemma byFiberEquiv_fst_val (k : ℕ) (b : Fin k × Fin k × Fin k × Fin k) :
    (byFiberEquiv k b).1.1 = byNat k b := by
  rcases b with ⟨i, j, p, q⟩
  change (finCubeEquiv k (j, q, p)).1 = byNat k (i, j, p, q)
  rw [finCubeEquiv_val, byNat_def]
lemma byFiberEquiv_snd (k : ℕ) (b : Fin k × Fin k × Fin k × Fin k) :
    (byFiberEquiv k b).2 = b.1 := rfl

/-- Every vertex `b` in $B$ satisfies `bxNat k b < k ^ 3`. -/
theorem bxNat_lt (k : ℕ) (b : Fin k × Fin k × Fin k × Fin k) : bxNat k b < k ^ 3 := by
  rw [← bxFiberEquiv_fst_val]
  exact (bxFiberEquiv k b).1.isLt
/-- Every vertex `b` in $B$ satisfies `byNat k b < k ^ 3`. -/
theorem byNat_lt (k : ℕ) (b : Fin k × Fin k × Fin k × Fin k) : byNat k b < k ^ 3 := by
  rw [← byFiberEquiv_fst_val]
  exact (byFiberEquiv k b).1.isLt

private lemma card_fiber_eq {α : Type*} [Fintype α] {k : ℕ} (e : α ≃ Fin (k ^ 3) × Fin k)
    (coord : α → ℕ) (hcoord : ∀ x, (e x).1.1 = coord x) (m : Fin (k ^ 3)) :
    #(Finset.univ.filter fun x : α ↦ coord x = m.1) = k := by
  classical
  let g : Fin k → α := fun t ↦ e.symm (m, t)
  have hg : Function.Injective g := fun _ _ h ↦ congrArg Prod.snd (e.symm.injective h)
  have heq : (Finset.univ.filter fun x ↦ coord x = m.1) = Finset.univ.image g := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ← hcoord,
      Fin.val_eq_val]
    exact ⟨fun hm ↦ ⟨(e x).2, by dsimp only [g]; rw [← hm, Prod.mk.eta, Equiv.symm_apply_apply]⟩,
      fun ⟨t, ht⟩ ↦ by rw [← ht]; dsimp only [g]; rw [Equiv.apply_symm_apply]⟩
  rw [heq, Finset.card_image_of_injective _ hg, Finset.card_fin]

/-- For every column index `m : Fin (k ^ 3)`, exactly `k` vertices in $B$ have `bxNat k b = m.1`.
-/
theorem card_filter_bxNat_eq (k : ℕ) (m : Fin (k ^ 3)) :
    #(Finset.univ.filter fun b : Fin k × Fin k × Fin k × Fin k ↦ bxNat k b = m.1) = k :=
  card_fiber_eq (bxFiberEquiv k) (bxNat k) (bxFiberEquiv_fst_val k) m
/-- For every row index `m : Fin (k ^ 3)`, exactly `k` vertices in $B$ have `byNat k b = m.1`. -/
theorem card_filter_byNat_eq (k : ℕ) (m : Fin (k ^ 3)) :
    #(Finset.univ.filter fun b : Fin k × Fin k × Fin k × Fin k ↦ byNat k b = m.1) = k :=
  card_fiber_eq (byFiberEquiv k) (byNat k) (byFiberEquiv_fst_val k) m

private lemma digit_coeff_small {K a s : ℤ} (hK : 2 ≤ K) (hs_lo : -(K - 1) ≤ s) (hs_hi : s ≤ K - 1)
    (habs : |a * K + s| < K) : a = -1 ∨ a = 0 ∨ a = 1 := by
  obtain ⟨h_lo, h_hi⟩ := abs_lt.mp habs
  have : -1 ≤ a := by nlinarith
  have : a ≤ 1 := by nlinarith
  omega
private lemma digit_coeff_cases {K d t : ℤ} (hK : 2 ≤ K)
    (ht_lo : -(K - 1) ≤ t) (ht_hi : t ≤ K - 1) :
    (d * K + t = 0 → d = 0 ∧ t = 0) ∧ (d * K + t = 1 → t = 1 ∨ t = 1 - K) ∧
    (d * K + t = -1 → t = -1 ∨ t = K - 1) := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
  · have hd0 : d = 0 := by nlinarith
    exact ⟨hd0, by subst hd0; linarith⟩
  · have : 0 ≤ d := by nlinarith
    have : d ≤ 1 := by nlinarith
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;>
      [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  · have : -1 ≤ d := by nlinarith
    have : d ≤ 0 := by nlinarith
    rcases (by omega : d = 0 ∨ d = -1) with rfl | rfl <;>
      [exact Or.inl (by linarith); exact Or.inr (by linarith)]
private lemma le_abs_add_abs_digits {K di dj dp dq a b : ℤ} (hK : 2 ≤ K)
    (hdp_lo : -(K - 1) ≤ dp) (hdp_hi : dp ≤ K - 1)
    (hdq_lo : -(K - 1) ≤ dq) (hdq_hi : dq ≤ K - 1)
    (hne : ¬ (di = 0 ∧ dj = 0 ∧ dp = 0 ∧ dq = 0))
    (ha_eq : di * K + dp = a) (hb_eq : dj * K + dq = b) :
    K ≤ |a * K + (-dq)| + |b * K + dp| := by
  by_cases hx : K ≤ |a * K + (-dq)|
  · linarith [abs_nonneg (b * K + dp)]
  · by_cases hy : K ≤ |b * K + dp|
    · linarith [abs_nonneg (a * K + (-dq))]
    · have ha_small := digit_coeff_small hK (by linarith) (by linarith) (lt_of_not_ge hx)
      have hb_small := digit_coeff_small hK hdp_lo hdp_hi (lt_of_not_ge hy)
      obtain ⟨ha0, ha1, ham1⟩ := digit_coeff_cases (d := di) hK hdp_lo hdp_hi
      obtain ⟨hb0, hb1, hbm1⟩ := digit_coeff_cases (d := dj) hK hdq_lo hdq_hi
      have h1 := le_abs_self (a * K + (-dq))
      have h2 := neg_le_abs (a * K + (-dq))
      have h3 := le_abs_self (b * K + dp)
      have h4 := neg_le_abs (b * K + dp)
      rcases ha_small with rfl | rfl | rfl <;> rcases hb_small with rfl | rfl | rfl
      · rcases ham1 ha_eq with rfl | rfl <;> rcases hbm1 hb_eq with rfl | rfl <;> linarith
      · obtain ⟨_, rfl⟩ := hb0 hb_eq
        linarith [abs_nonneg dp]
      · rcases ham1 ha_eq with rfl | rfl <;> rcases hb1 hb_eq with rfl | rfl <;> linarith
      · obtain ⟨_, rfl⟩ := ha0 ha_eq
        linarith [abs_nonneg (-dq)]
      · obtain ⟨hdi, hdp⟩ := ha0 ha_eq
        obtain ⟨hdj, hdq⟩ := hb0 hb_eq
        exact absurd ⟨hdi, hdj, hdp, hdq⟩ hne
      · obtain ⟨_, rfl⟩ := ha0 ha_eq
        linarith [abs_nonneg (-dq)]
      · rcases ha1 ha_eq with rfl | rfl <;> rcases hbm1 hb_eq with rfl | rfl <;> linarith
      · obtain ⟨_, rfl⟩ := hb0 hb_eq
        linarith [abs_nonneg dp]
      · rcases ha1 ha_eq with rfl | rfl <;> rcases hb1 hb_eq with rfl | rfl <;> linarith

/-- Any two distinct vertices `b₁ ≠ b₂` in the middle clique $B$ of $G_k$ (`2 ≤ k`) are at
Manhattan grid distance at least `k`. -/
theorem le_natAbs_sub_bxNat_add_byNat {k : ℕ} (hk : 2 ≤ k)
    {b₁ b₂ : Fin k × Fin k × Fin k × Fin k} (hne : b₁ ≠ b₂) :
    k ≤ ((bxNat k b₁ : ℤ) - (bxNat k b₂ : ℤ)).natAbs +
      ((byNat k b₁ : ℤ) - (byNat k b₂ : ℤ)).natAbs := by
  rcases b₁ with ⟨i₁, j₁, p₁, q₁⟩
  rcases b₂ with ⟨i₂, j₂, p₂, q₂⟩
  have hq1_cast : ((k - 1 - q₁.1 : ℕ) : ℤ) = (k : ℤ) - 1 - q₁.1 := by have := q₁.isLt; omega
  have hq2_cast : ((k - 1 - q₂.1 : ℕ) : ℤ) = (k : ℤ) - 1 - q₂.1 := by have := q₂.isLt; omega
  have hdx : (bxNat k (i₁, j₁, p₁, q₁) : ℤ) - (bxNat k (i₂, j₂, p₂, q₂) : ℤ) =
      (((i₁.1 : ℤ) - i₂.1) * k + ((p₁.1 : ℤ) - p₂.1)) * k + (-((q₁.1 : ℤ) - q₂.1)) := by
    rw [bxNat_def, bxNat_def]
    push_cast [hq1_cast, hq2_cast]
    ring
  have hdy : (byNat k (i₁, j₁, p₁, q₁) : ℤ) - (byNat k (i₂, j₂, p₂, q₂) : ℤ) =
      (((j₁.1 : ℤ) - j₂.1) * k + ((q₁.1 : ℤ) - q₂.1)) * k + ((p₁.1 : ℤ) - p₂.1) := by
    rw [byNat_def, byNat_def]
    push_cast
    ring
  have hz := le_abs_add_abs_digits (K := (k : ℤ))
    (di := (i₁.1 : ℤ) - i₂.1) (dj := (j₁.1 : ℤ) - j₂.1)
    (dp := (p₁.1 : ℤ) - p₂.1) (dq := (q₁.1 : ℤ) - q₂.1) (by exact_mod_cast hk)
    (by have := p₂.isLt; omega) (by have := p₁.isLt; omega)
    (by have := q₂.isLt; omega) (by have := q₁.isLt; omega)
    (fun ⟨hi, hj, hp, hq⟩ ↦ hne (by
      rw [show i₁ = i₂ from Fin.ext (by omega), show j₁ = j₂ from Fin.ext (by omega),
        show p₁ = p₂ from Fin.ext (by omega), show q₁ = q₂ from Fin.ext (by omega)])) rfl rfl
  rw [← hdx, ← hdy, ← Int.natCast_natAbs, ← Int.natCast_natAbs] at hz
  exact_mod_cast hz

/-- The explicit graph $G_k$ on `Fin (k ^ 3) ⊕ (Fin k × Fin k × Fin k × Fin k) ⊕ Fin (k ^ 3)`
consisting of cliques $A$, $B$, $C$ of sizes $k^3$, $k^4$, $k^3$, no edges between $A$ and $C$,
edges `(r, b)` iff `r.1 < bxNat k b`, and edges `(b, s)` iff `byNat k b < s.1`. -/
@[expose] def highSymmDiffGraph (k : ℕ) :
    SimpleGraph (Fin (k ^ 3) ⊕ (Fin k × Fin k × Fin k × Fin k) ⊕ Fin (k ^ 3)) where
  Adj u v := match u, v with
    | .inl r₁, .inl r₂ => r₁ ≠ r₂ | .inr (.inl b₁), .inr (.inl b₂) => b₁ ≠ b₂
    | .inr (.inr s₁), .inr (.inr s₂) => s₁ ≠ s₂
    | .inl r, .inr (.inl b) | .inr (.inl b), .inl r => r.1 < bxNat k b
    | .inr (.inl b), .inr (.inr s) | .inr (.inr s), .inr (.inl b) => byNat k b < s.1
    | .inl _, .inr (.inr _) | .inr (.inr _), .inl _ => False
  symm := ⟨fun u v ↦ by
    rcases u with r₁ | (b₁ | s₁) <;> rcases v with r₂ | (b₂ | s₂) <;> simp only [ne_comm, imp_self]⟩
  loopless := ⟨fun u ↦ by rcases u with r | (b | s) <;> simp⟩
lemma highSymmDiffGraph_def (k : ℕ) :
    highSymmDiffGraph k =
      { Adj := fun u v ↦ match u, v with
          | .inl r₁, .inl r₂ => r₁ ≠ r₂ | .inr (.inl b₁), .inr (.inl b₂) => b₁ ≠ b₂
          | .inr (.inr s₁), .inr (.inr s₂) => s₁ ≠ s₂
          | .inl r, .inr (.inl b) | .inr (.inl b), .inl r => r.1 < bxNat k b
          | .inr (.inl b), .inr (.inr s) | .inr (.inr s), .inr (.inl b) => byNat k b < s.1
          | .inl _, .inr (.inr _) | .inr (.inr _), .inl _ => False
        symm := ⟨fun u v ↦ by
          rcases u with r₁ | (b₁ | s₁) <;> rcases v with r₂ | (b₂ | s₂) <;>
            simp only [ne_comm, imp_self]⟩
        loopless := ⟨fun u ↦ by rcases u with r | (b | s) <;> simp⟩ } := rfl
@[simp, grind =] lemma highSymmDiffGraph_adj_inl_inl (k : ℕ) (r₁ r₂ : Fin (k ^ 3)) :
    (highSymmDiffGraph k).Adj (.inl r₁) (.inl r₂) ↔ r₁ ≠ r₂ := Iff.rfl
@[simp, grind =] lemma highSymmDiffGraph_adj_inr_inl_inr_inl (k : ℕ)
    (b₁ b₂ : Fin k × Fin k × Fin k × Fin k) :
    (highSymmDiffGraph k).Adj (.inr (.inl b₁)) (.inr (.inl b₂)) ↔ b₁ ≠ b₂ := Iff.rfl
@[simp, grind =] lemma highSymmDiffGraph_adj_inr_inr_inr_inr (k : ℕ) (s₁ s₂ : Fin (k ^ 3)) :
    (highSymmDiffGraph k).Adj (.inr (.inr s₁)) (.inr (.inr s₂)) ↔ s₁ ≠ s₂ := Iff.rfl
@[simp, grind =] lemma highSymmDiffGraph_adj_inl_inr_inl (k : ℕ) (r : Fin (k ^ 3))
    (b : Fin k × Fin k × Fin k × Fin k) :
    (highSymmDiffGraph k).Adj (.inl r) (.inr (.inl b)) ↔ r.1 < bxNat k b := Iff.rfl
@[simp, grind =] lemma highSymmDiffGraph_adj_inr_inl_inl (k : ℕ)
    (b : Fin k × Fin k × Fin k × Fin k) (r : Fin (k ^ 3)) :
    (highSymmDiffGraph k).Adj (.inr (.inl b)) (.inl r) ↔ r.1 < bxNat k b := Iff.rfl
@[simp, grind =] lemma highSymmDiffGraph_adj_inr_inl_inr_inr (k : ℕ)
    (b : Fin k × Fin k × Fin k × Fin k) (s : Fin (k ^ 3)) :
    (highSymmDiffGraph k).Adj (.inr (.inl b)) (.inr (.inr s)) ↔ byNat k b < s.1 := Iff.rfl
@[simp, grind =] lemma highSymmDiffGraph_adj_inr_inr_inr_inl (k : ℕ) (s : Fin (k ^ 3))
    (b : Fin k × Fin k × Fin k × Fin k) :
    (highSymmDiffGraph k).Adj (.inr (.inr s)) (.inr (.inl b)) ↔ byNat k b < s.1 := Iff.rfl
@[simp] lemma highSymmDiffGraph_adj_inl_inr_inr (k : ℕ) (r s : Fin (k ^ 3)) :
    ¬ (highSymmDiffGraph k).Adj (.inl r) (.inr (.inr s)) := id
@[simp] lemma highSymmDiffGraph_adj_inr_inr_inl (k : ℕ) (s r : Fin (k ^ 3)) :
    ¬ (highSymmDiffGraph k).Adj (.inr (.inr s)) (.inl r) := id

private lemma card_le_vertexSymmDiff_of_mapsTo {V α : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (S : Finset α) {f : α → V} (hf : Function.Injective f)
    (hmem : ∀ a ∈ S, f a ∈ distinguishingSet G u v) :
    #S ≤ vertexSymmDiff G u v := by
  classical
  rw [vertexSymmDiff_def, ← Finset.card_image_of_injective S hf, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard fun z hz ↦
    let ⟨a, ha, hfa⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz); hfa ▸ hmem a ha
private lemma le_cube_sub_one_of_two_le {k : ℕ} (hk : 2 ≤ k) : k ≤ k ^ 3 - 1 := by
  have hk2 : 4 ≤ k ^ 2 := by nlinarith
  have hk3 : k + 1 ≤ k ^ 3 := by nlinarith [show k ^ 3 = k * k ^ 2 by ring]
  omega
private lemma erase_le_vertexSymmDiff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) {u v : V} (r : Fin (k ^ 3)) {f : Fin (k ^ 3) → V} (hf : Function.Injective f)
    (hmem : ∀ r' : Fin (k ^ 3), r' ≠ r → f r' ∈ distinguishingSet G u v) :
    k ≤ vertexSymmDiff G u v := by
  let S : Finset (Fin (k ^ 3)) := Finset.univ.erase r
  have hcard : #S = k ^ 3 - 1 := by simp [S]
  exact (le_cube_sub_one_of_two_le hk).trans (hcard ▸
    card_le_vertexSymmDiff_of_mapsTo S hf fun r' hr' ↦ hmem r' (Finset.mem_erase.mp hr').1)

private lemma le_vertexSymmDiff_highSymmDiffGraph_A_A {k : ℕ} {r₁ r₂ : Fin (k ^ 3)}
    (hne : r₁ ≠ r₂) : k ≤ vertexSymmDiff (highSymmDiffGraph k) (.inl r₁) (.inl r₂) := by
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · rw [vertexSymmDiff_comm]
    exact this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine (card_filter_bxNat_eq k r₂).symm.trans_le
    (card_le_vertexSymmDiff_of_mapsTo _ (Sum.inr_injective.comp Sum.inl_injective) fun b hb ↦ ?_)
  have hb_eq : bxNat k b = r₂.1 := (Finset.mem_filter.mp hb).2
  exact ⟨by simp, by simp, by simp [hb_eq, Fin.lt_def.mp hlt]⟩
private lemma le_vertexSymmDiff_highSymmDiffGraph_C_C {k : ℕ} {s₁ s₂ : Fin (k ^ 3)}
    (hne : s₁ ≠ s₂) :
    k ≤ vertexSymmDiff (highSymmDiffGraph k) (.inr (.inr s₁)) (.inr (.inr s₂)) := by
  wlog hlt : s₁ < s₂ generalizing s₁ s₂
  · rw [vertexSymmDiff_comm]
    exact this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine (card_filter_byNat_eq k s₁).symm.trans_le
    (card_le_vertexSymmDiff_of_mapsTo _ (Sum.inr_injective.comp Sum.inl_injective) fun b hb ↦ ?_)
  have hb_eq : byNat k b = s₁.1 := (Finset.mem_filter.mp hb).2
  exact ⟨by simp, by simp, by simp [hb_eq, Fin.lt_def.mp hlt]⟩
private lemma le_vertexSymmDiff_highSymmDiffGraph_A_C {k : ℕ} (hk : 2 ≤ k) (r s : Fin (k ^ 3)) :
    k ≤ vertexSymmDiff (highSymmDiffGraph k) (.inl r) (.inr (.inr s)) :=
  erase_le_vertexSymmDiff hk r Sum.inl_injective fun r' hne ↦ by
    simp [mem_distinguishingSet, hne, hne.symm]
private lemma le_vertexSymmDiff_highSymmDiffGraph_A_B {k : ℕ} (hk : 2 ≤ k)
    (r : Fin (k ^ 3)) (b : Fin k × Fin k × Fin k × Fin k) :
    k ≤ vertexSymmDiff (highSymmDiffGraph k) (.inl r) (.inr (.inl b)) := by
  by_cases h0 : bxNat k b = 0
  · exact erase_le_vertexSymmDiff hk r Sum.inl_injective fun r' hne ↦ by
      simp [mem_distinguishingSet, hne, hne.symm, h0]
  · let m₀ : Fin (k ^ 3) := ⟨0, Nat.pow_pos (by omega)⟩
    refine (card_filter_bxNat_eq k m₀).symm.trans_le (card_le_vertexSymmDiff_of_mapsTo _
      (Sum.inr_injective.comp Sum.inl_injective) fun b' hb' ↦ ?_)
    have hb'_eq : bxNat k b' = 0 := (Finset.mem_filter.mp hb').2
    have hb'_ne : b' ≠ b := fun heq ↦ h0 (heq ▸ hb'_eq)
    simp [mem_distinguishingSet, hb'_eq, hb'_ne, hb'_ne.symm]
private lemma le_vertexSymmDiff_highSymmDiffGraph_B_C {k : ℕ} (hk : 2 ≤ k)
    (b : Fin k × Fin k × Fin k × Fin k) (s : Fin (k ^ 3)) :
    k ≤ vertexSymmDiff (highSymmDiffGraph k) (.inr (.inl b)) (.inr (.inr s)) := by
  by_cases htop : byNat k b = k ^ 3 - 1
  · exact erase_le_vertexSymmDiff hk s (Sum.inr_injective.comp Sum.inr_injective) fun s' hne ↦ by
      have hnotlt : ¬ k ^ 3 - 1 < s'.1 := by have := s'.isLt; omega
      simp [mem_distinguishingSet, hne, hne.symm, htop, hnotlt]
  · let mtop : Fin (k ^ 3) := ⟨k ^ 3 - 1, Nat.sub_lt (Nat.pow_pos (by omega)) zero_lt_one⟩
    refine (card_filter_byNat_eq k mtop).symm.trans_le (card_le_vertexSymmDiff_of_mapsTo _
      (Sum.inr_injective.comp Sum.inl_injective) fun b' hb' ↦ ?_)
    have hb'_eq : byNat k b' = k ^ 3 - 1 := (Finset.mem_filter.mp hb').2
    have hb'_ne : b' ≠ b := fun heq ↦ htop (heq ▸ hb'_eq)
    have hnotlt : ¬ k ^ 3 - 1 < s.1 := by have := s.isLt; omega
    simp [mem_distinguishingSet, hb'_eq, hb'_ne, hb'_ne.symm, hnotlt]
private lemma le_vertexSymmDiff_highSymmDiffGraph_B_B {k : ℕ} (hk : 2 ≤ k)
    {b₁ b₂ : Fin k × Fin k × Fin k × Fin k} (hne : b₁ ≠ b₂) :
    k ≤ vertexSymmDiff (highSymmDiffGraph k) (.inr (.inl b₁)) (.inr (.inl b₂)) := by
  have hx₁ := bxNat_lt k b₁
  have hx₂ := bxNat_lt k b₂
  have hy₁ := byNat_lt k b₁
  have hy₂ := byNat_lt k b₂
  let Ix := Finset.Ico (min (bxNat k b₁) (bxNat k b₂)) (max (bxNat k b₁) (bxNat k b₂))
  let Iy := Finset.Ico (min (byNat k b₁) (byNat k b₂) + 1) (max (byNat k b₁) (byNat k b₂) + 1)
  let f : {m // m ∈ Ix} ⊕ {m // m ∈ Iy} →
      Fin (k ^ 3) ⊕ (Fin k × Fin k × Fin k × Fin k) ⊕ Fin (k ^ 3) :=
    Sum.elim
      (fun m ↦ .inl ⟨m.1, lt_of_lt_of_le (Finset.mem_Ico.mp m.2).2 (max_le hx₁.le hx₂.le)⟩)
      (fun m ↦ .inr (.inr ⟨m.1,
        lt_of_lt_of_le (Finset.mem_Ico.mp m.2).2 (Nat.succ_le_of_lt (max_lt hy₁ hy₂))⟩))
  have hf_inj : Function.Injective f := by
    rintro (m₁ | m₁) (m₂ | m₂) heq <;> try cases heq
    · exact congrArg Sum.inl (Subtype.ext (Fin.mk.inj (Sum.inl.inj heq)))
    · exact congrArg Sum.inr (Subtype.ext (Fin.mk.inj (Sum.inr.inj (Sum.inr.inj heq))))
  have hcard : #(Ix.attach.disjSum Iy.attach) =
      ((bxNat k b₁ : ℤ) - (bxNat k b₂ : ℤ)).natAbs +
        ((byNat k b₁ : ℤ) - (byNat k b₂ : ℤ)).natAbs := by
    rw [Finset.card_disjSum, Finset.card_attach, Finset.card_attach, Nat.card_Ico, Nat.card_Ico]
    omega
  refine (le_natAbs_sub_bxNat_add_byNat hk hne).trans (hcard ▸ ?_)
  refine card_le_vertexSymmDiff_of_mapsTo (Ix.attach.disjSum Iy.attach) hf_inj fun z _ ↦ ?_
  rcases z with ⟨m, hm⟩ | ⟨m, hm⟩ <;> obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hm
  · exact ⟨by simp [f], by simp [f], by change m < bxNat k b₁ ↔ ¬ m < bxNat k b₂; omega⟩
  · exact ⟨by simp [f], by simp [f], by change byNat k b₁ < m ↔ ¬ byNat k b₂ < m; omega⟩

/-- For `k ≥ 2`, every pair of distinct vertices in `highSymmDiffGraph k` has pairwise symmetric
difference at least `k`. -/
theorem le_vertexSymmDiff_highSymmDiffGraph {k : ℕ} (hk : 2 ≤ k)
    {u v : Fin (k ^ 3) ⊕ (Fin k × Fin k × Fin k × Fin k) ⊕ Fin (k ^ 3)} (huv : u ≠ v) :
    k ≤ vertexSymmDiff (highSymmDiffGraph k) u v := by
  rcases u with r₁ | (b₁ | s₁) <;> rcases v with r₂ | (b₂ | s₂)
  · exact le_vertexSymmDiff_highSymmDiffGraph_A_A fun h ↦ huv (congrArg Sum.inl h)
  · exact le_vertexSymmDiff_highSymmDiffGraph_A_B hk r₁ b₂
  · exact le_vertexSymmDiff_highSymmDiffGraph_A_C hk r₁ s₂
  · rw [vertexSymmDiff_comm]; exact le_vertexSymmDiff_highSymmDiffGraph_A_B hk r₂ b₁
  · exact le_vertexSymmDiff_highSymmDiffGraph_B_B hk fun h ↦ huv (congrArg (Sum.inr ∘ Sum.inl) h)
  · exact le_vertexSymmDiff_highSymmDiffGraph_B_C hk b₁ s₂
  · rw [vertexSymmDiff_comm]; exact le_vertexSymmDiff_highSymmDiffGraph_A_C hk r₂ s₁
  · rw [vertexSymmDiff_comm]; exact le_vertexSymmDiff_highSymmDiffGraph_B_C hk b₂ s₁
  · exact le_vertexSymmDiff_highSymmDiffGraph_C_C fun h ↦ huv (congrArg (Sum.inr ∘ Sum.inr) h)

/-- For `k ≥ 2`, the symmetric difference parameter of `highSymmDiffGraph k` is at least `k`. -/
theorem le_symmDiffParam_highSymmDiffGraph {k : ℕ} (hk : 2 ≤ k) :
    k ≤ symmDiffParam (highSymmDiffGraph k) := by
  have hk3 : 2 ≤ k ^ 3 := by have := le_cube_sub_one_of_two_le hk; omega
  have : Nontrivial (Fin (k ^ 3) ⊕ (Fin k × Fin k × Fin k × Fin k) ⊕ Fin (k ^ 3)) :=
    ⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, fun h ↦ by cases h⟩
  exact le_symmDiffParam_of_forall_ne fun _ _ huv ↦ le_vertexSymmDiff_highSymmDiffGraph hk huv

/-- Column-first linear ordering bijection `(Fin k × Fin k × Fin k × Fin k) ≃ Fin (k ^ 4)` mapping
`b` to `bxNat k b * k + b.2.1.1`. -/
@[expose] def bxOrderEquiv (k : ℕ) : (Fin k × Fin k × Fin k × Fin k) ≃ Fin (k ^ 4) :=
  (bxFiberEquiv k).trans (finProdFinEquiv.trans (finCongr (by ring)))
lemma bxOrderEquiv_def (k : ℕ) :
    bxOrderEquiv k = (bxFiberEquiv k).trans (finProdFinEquiv.trans (finCongr (by ring))) := rfl
lemma bxOrderEquiv_val (k : ℕ) (b : Fin k × Fin k × Fin k × Fin k) :
    (bxOrderEquiv k b).1 = bxNat k b * k + b.2.1.1 := by
  change (bxFiberEquiv k b).2.1 + k * (bxFiberEquiv k b).1.1 = bxNat k b * k + b.2.1.1
  rw [bxFiberEquiv_fst_val, bxFiberEquiv_snd]
  ring

/-- Row-first linear ordering bijection `(Fin k × Fin k × Fin k × Fin k) ≃ Fin (k ^ 4)` mapping `b`
to `byNat k b * k + b.1.1`. -/
@[expose] def byOrderEquiv (k : ℕ) : (Fin k × Fin k × Fin k × Fin k) ≃ Fin (k ^ 4) :=
  (byFiberEquiv k).trans (finProdFinEquiv.trans (finCongr (by ring)))
lemma byOrderEquiv_def (k : ℕ) :
    byOrderEquiv k = (byFiberEquiv k).trans (finProdFinEquiv.trans (finCongr (by ring))) := rfl
lemma byOrderEquiv_val (k : ℕ) (b : Fin k × Fin k × Fin k × Fin k) :
    (byOrderEquiv k b).1 = byNat k b * k + b.1.1 := by
  change (byFiberEquiv k b).2.1 + k * (byFiberEquiv k b).1.1 = byNat k b * k + b.1.1
  rw [byFiberEquiv_fst_val, byFiberEquiv_snd]
  ring

/-- The permutation on `Fin (k ^ 4)` relating the column-first (`bxNat`) and row-first (`byNat`)
half-graph orderings of the middle clique $B$ of `highSymmDiffGraph k`. -/
@[expose] def highSymmDiffPerm (k : ℕ) : Equiv.Perm (Fin (k ^ 4)) :=
  (bxOrderEquiv k).symm.trans (byOrderEquiv k)
lemma highSymmDiffPerm_def (k : ℕ) :
    highSymmDiffPerm k = (bxOrderEquiv k).symm.trans (byOrderEquiv k) := rfl

private lemma mul_add_sub_one_lt_mul_add_iff {k x y j : ℕ} (hk : 1 ≤ k) (hj : j < k) :
    x * k + (k - 1) < y * k + j ↔ x < y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt : (x + 1) * k < (y + 1) * k :=
      calc (x + 1) * k = x * k + k := by ring
        _ = x * k + ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
        _ = x * k + (k - 1) + 1 := by ring
        _ ≤ y * k + j := h
        _ < y * k + k := by omega
        _ = (y + 1) * k := by ring
    exact Nat.succ_lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)
  · calc x * k + (k - 1) < x * k + k := by omega
      _ = (x + 1) * k := by ring
      _ ≤ y * k := Nat.mul_le_mul_right k h
      _ ≤ y * k + j := Nat.le_add_right _ _
private lemma mul_add_lt_mul_iff {k y s i : ℕ} (hi : i < k) : y * k + i < s * k ↔ y < s :=
  ⟨fun h ↦ Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right _ _) h),
   fun h ↦ calc y * k + i < y * k + k := by omega
     _ = (y + 1) * k := by ring
     _ ≤ s * k := Nat.mul_le_mul_right k h⟩

/-- Explicit induced-subgraph embedding of `highSymmDiffGraph k` (`1 ≤ k`) into the canonical ABC
graph `modelABCGraph (k ^ 4) (highSymmDiffPerm k)`. -/
@[expose] def highSymmDiffEmbedding {k : ℕ} (hk : 1 ≤ k) :
    highSymmDiffGraph k ↪g modelABCGraph (k ^ 4) (highSymmDiffPerm k) where
  toFun := Sum.elim
    (fun r ↦ .inl ⟨r.1 * k + (k - 1),
      calc r.1 * k + (k - 1) < r.1 * k + k := by omega
        _ = (r.1 + 1) * k := by ring
        _ ≤ k ^ 3 * k := Nat.mul_le_mul_right k r.isLt
        _ = k ^ 4 := by ring⟩)
    (Sum.elim
      (fun b ↦ .inr (.inl (bxOrderEquiv k b)))
      (fun s ↦ .inr (.inr ⟨s.1 * k, (Nat.mul_lt_mul_of_pos_right s.isLt hk).trans_eq (by ring)⟩)))
  inj' := by
    rintro (r₁ | (b₁ | s₁)) (r₂ | (b₂ | s₂)) heq <;> try cases heq
    · have hval : r₁.1 * k + (k - 1) = r₂.1 * k + (k - 1) := Fin.mk.inj (Sum.inl.inj heq)
      exact congrArg Sum.inl (Fin.ext (by nlinarith))
    · exact congrArg (Sum.inr ∘ Sum.inl)
        ((bxOrderEquiv k).injective (Sum.inl.inj (Sum.inr.inj heq)))
    · have hval : s₁.1 * k = s₂.1 * k := Fin.mk.inj (Sum.inr.inj (Sum.inr.inj heq))
      exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by nlinarith))
  map_rel_iff' := by
    have hab : ∀ (r : Fin (k ^ 3)) (b : Fin k × Fin k × Fin k × Fin k),
        r.1 * k + (k - 1) < (bxOrderEquiv k b).1 ↔ r.1 < bxNat k b := fun r b ↦ by
      rw [bxOrderEquiv_val]
      exact mul_add_sub_one_lt_mul_add_iff hk b.2.1.isLt
    have hbc : ∀ (b : Fin k × Fin k × Fin k × Fin k) (s : Fin (k ^ 3)),
        (highSymmDiffPerm k (bxOrderEquiv k b)).1 < s.1 * k ↔ byNat k b < s.1 := fun b s ↦ by
      simp only [highSymmDiffPerm_def, Equiv.trans_apply, Equiv.symm_apply_apply, byOrderEquiv_val]
      exact mul_add_lt_mul_iff b.1.isLt
    rintro (r₁ | (b₁ | s₁)) (r₂ | (b₂ | s₂))
    · simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, modelABCGraph_adj_inl_inl,
        highSymmDiffGraph_adj_inl_inl, ne_eq, Fin.ext_iff]
      exact ⟨fun h heq ↦ h (by rw [heq]), fun h heq ↦ h (by nlinarith)⟩
    · simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr,
        modelABCGraph_adj_inl_inr_inl, highSymmDiffGraph_adj_inl_inr_inl]
      exact hab r₁ b₂
    · simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr,
        modelABCGraph_adj_inl_inr_inr, highSymmDiffGraph_adj_inl_inr_inr]
    · simp only [Function.Embedding.coeFn_mk, Sum.elim_inr, Sum.elim_inl,
        modelABCGraph_adj_inr_inl_inl, highSymmDiffGraph_adj_inr_inl_inl]
      exact hab r₂ b₁
    · simp only [Function.Embedding.coeFn_mk, Sum.elim_inr, Sum.elim_inl,
        modelABCGraph_adj_inr_inl_inr_inl, highSymmDiffGraph_adj_inr_inl_inr_inl, ne_eq]
      exact (bxOrderEquiv k).injective.ne_iff
    · simp only [Function.Embedding.coeFn_mk, Sum.elim_inr, Sum.elim_inl,
        modelABCGraph_adj_inr_inl_inr_inr, highSymmDiffGraph_adj_inr_inl_inr_inr]
      exact hbc b₁ s₂
    · simp only [Function.Embedding.coeFn_mk, Sum.elim_inr, Sum.elim_inl,
        modelABCGraph_adj_inr_inr_inl, highSymmDiffGraph_adj_inr_inr_inl]
    · simp only [Function.Embedding.coeFn_mk, Sum.elim_inr, Sum.elim_inl,
        modelABCGraph_adj_inr_inr_inr_inl, highSymmDiffGraph_adj_inr_inr_inr_inl]
      exact hbc b₂ s₁
    · simp only [Function.Embedding.coeFn_mk, Sum.elim_inr, modelABCGraph_adj_inr_inr_inr_inr,
        highSymmDiffGraph_adj_inr_inr_inr_inr, ne_eq, Fin.ext_iff]
      exact ⟨fun h heq ↦ h (by rw [heq]), fun h heq ↦ h (by nlinarith)⟩
@[simp, grind =] lemma highSymmDiffEmbedding_inr_inl {k : ℕ} (hk : 1 ≤ k)
    (b : Fin k × Fin k × Fin k × Fin k) :
    highSymmDiffEmbedding hk (.inr (.inl b)) = .inr (.inl (bxOrderEquiv k b)) := rfl

/-- For `k ≥ 2`, the canonical ABC graph `modelABCGraph (k ^ 4) (highSymmDiffPerm k)` has symmetric
difference parameter at least `k`. -/
theorem le_symmDiffParam_modelABCGraph_highSymmDiffPerm {k : ℕ} (hk : 2 ≤ k) :
    k ≤ symmDiffParam (modelABCGraph (k ^ 4) (highSymmDiffPerm k)) :=
  (le_symmDiffParam_highSymmDiffGraph hk).trans
    (PaperLib.SimpleGraph.Embedding.symmDiffParam_le (highSymmDiffEmbedding (by omega : 1 ≤ k)))

/-- The class of ABC graphs has unbounded symmetric difference. -/
theorem hasUnboundedSymmDiff_abcGraphClass :
    PaperLib.SimpleGraph.GraphClass.HasUnboundedSymmDiff abcGraphClass := by
  rw [PaperLib.SimpleGraph.GraphClass.hasUnboundedSymmDiff_def]
  intro k
  let m : ℕ := k + 2
  refine ⟨Fin (m ^ 4) ⊕ Fin (m ^ 4) ⊕ Fin (m ^ 4), inferInstance,
    modelABCGraph (m ^ 4) (highSymmDiffPerm m),
    (abcGraphClass_apply (modelABCGraph (m ^ 4) (highSymmDiffPerm m))).mpr
      (isABCGraph_modelABCGraph (Nat.one_le_pow 4 m (by omega)) (highSymmDiffPerm m)), ?_⟩
  exact lt_of_lt_of_le (by omega : k < m)
    (le_symmDiffParam_modelABCGraph_highSymmDiffPerm (by omega))

end HighSymmDiff

end Papers.arxiv_2301_09493
