module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Sun, "Some Ramsey-type results",
   arXiv:2305.01909 (v2), https://arxiv.org/abs/2305.01909. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01909.Defs

/-!
# Special Graph Constructions, Forbidden Families, and Maximum-Degree Characterization

Defines the Figure 1 graph $T_n$ (`splitApexGraph`), the canonical forbidden-subgraph families of
`arXiv:2305.01909v2`, their monotonicity properties, and the maximum-degree characterization
(`bounded_maxDegree_iff`).

## Main declarations

- **Figure 1 graph $T_n$**:
  `splitApexGraph`, `connected_splitApexGraph`, `splitApexGraph_mono`,
  `isIndContained_completeBipartite_splitApexGraph`.
- **Canonical forbidden-subgraph families**:
  `connectedDegTwoForbiddenFamily`, `connectedLocalIndepTwoForbiddenFamily`,
  `connectedNeighborCompTwoForbiddenFamily`, `connectedAdhesionTwoForbiddenFamily`,
  `maxDegreeForbiddenFamily`, `largeDegForbiddenFamily`, `largeLocalIndepForbiddenFamily`,
  `largeNeighborCompForbiddenFamily`, `largeAdhesionForbiddenFamily`,
  `degTwoForbiddenFamily`, `localIndepTwoForbiddenFamily`,
  `neighborCompTwoForbiddenFamily`, `adhesionTwoForbiddenFamily`.
- **Bounded maximum degree**:
  `bounded_maxDegree_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.01909v2`):
- `main.tex:76-181`: special graph constructions $K_{1,n}^*$, $K_n^*$, $CK_n$,
  $T_n$ (`splitApexGraph`), and $K_n^n$.
- `main.tex:187-252, 490-529`: forbidden-subgraph families for bounded vertex-parameter counts.
- `main.tex:221-222`: bounded maximum degree characterization (`bounded_maxDegree_iff`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for
`\label{finite, local stable number}`.
-/

public section

namespace Papers.arxiv_2305_01909

open SimpleGraph

/-! ### 1. Figure 1 Graph $T_n$ (`splitApexGraph`) -/

/-- The graph $T_n$: obtained from the split join $K_n + E_n$ by adding an apex vertex `Sum.inr ()`
adjacent to every vertex of $E_n$ (`Sum.inl (Sum.inr j)`) and non-adjacent to $K_n$
(`Sum.inl (Sum.inl i)`). -/
def splitApexGraph (n : ℕ) : SimpleGraph ((Fin n ⊕ Fin n) ⊕ Unit) where
  Adj x y :=
    match x, y with
    | .inl (.inl i), .inl (.inl j) => i ≠ j
    | .inl (.inl _), .inl (.inr _) => True
    | .inl (.inr _), .inl (.inl _) => True
    | .inl (.inr _), .inl (.inr _) => False
    | .inl (.inr _), .inr () => True
    | .inr (), .inl (.inr _) => True
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with (i | i) | ⟨⟩ <;> rcases y with (j | j) | ⟨⟩ <;>
      first | exact h.symm | exact trivial | exact False.elim h⟩
  loopless := ⟨fun x h ↦ by
    rcases x with (i | i) | ⟨⟩ <;> first | exact h rfl | exact h⟩

lemma splitApexGraph_def (n : ℕ) (x y : (Fin n ⊕ Fin n) ⊕ Unit) :
    (splitApexGraph n).Adj x y ↔
      match x, y with
      | .inl (.inl i), .inl (.inl j) => i ≠ j
      | .inl (.inl _), .inl (.inr _) => True
      | .inl (.inr _), .inl (.inl _) => True
      | .inl (.inr _), .inl (.inr _) => False
      | .inl (.inr _), .inr () => True
      | .inr (), .inl (.inr _) => True
      | _, _ => False := by rfl

@[simp]
lemma splitApexGraph_adj_clique_clique (n : ℕ) (i j : Fin n) :
    (splitApexGraph n).Adj (.inl (.inl i)) (.inl (.inl j)) ↔ i ≠ j := by rfl

@[simp]
lemma splitApexGraph_adj_clique_indep (n : ℕ) (i j : Fin n) :
    (splitApexGraph n).Adj (.inl (.inl i)) (.inl (.inr j)) := trivial

@[simp]
lemma splitApexGraph_adj_indep_clique (n : ℕ) (i j : Fin n) :
    (splitApexGraph n).Adj (.inl (.inr i)) (.inl (.inl j)) := trivial

@[simp]
lemma splitApexGraph_adj_indep_indep (n : ℕ) (i j : Fin n) :
    ¬ (splitApexGraph n).Adj (.inl (.inr i)) (.inl (.inr j)) := not_false

@[simp]
lemma splitApexGraph_adj_indep_apex (n : ℕ) (j : Fin n) (u : Unit) :
    (splitApexGraph n).Adj (.inl (.inr j)) (.inr u) := by cases u; trivial

@[simp]
lemma splitApexGraph_adj_apex_indep (n : ℕ) (u : Unit) (j : Fin n) :
    (splitApexGraph n).Adj (.inr u) (.inl (.inr j)) := by cases u; trivial

@[simp]
lemma splitApexGraph_adj_clique_apex (n : ℕ) (i : Fin n) (u : Unit) :
    ¬ (splitApexGraph n).Adj (.inl (.inl i)) (.inr u) := by cases u; exact not_false

@[simp]
lemma splitApexGraph_adj_apex_clique (n : ℕ) (u : Unit) (i : Fin n) :
    ¬ (splitApexGraph n).Adj (.inr u) (.inl (.inl i)) := by cases u; exact not_false

lemma splitApexGraph_adj_apex_apex (n : ℕ) (u v : Unit) :
    ¬ (splitApexGraph n).Adj (.inr u) (.inr v) := by cases u; cases v; exact not_false

/-- Decidable adjacency on `splitApexGraph n`. -/
instance instDecidableRelSplitApexGraph (n : ℕ) : DecidableRel (splitApexGraph n).Adj :=
  fun x y ↦ by
    rw [splitApexGraph_def]
    cases x with
    | inl a => cases a <;> cases y with
      | inl b => cases b <;> infer_instance
      | inr u => cases u; infer_instance
    | inr u => cases u; cases y with
      | inl b => cases b <;> infer_instance
      | inr v => cases v; infer_instance

/-- `splitApexGraph n` is connected for every `n : ℕ`. -/
theorem connected_splitApexGraph (n : ℕ) : (splitApexGraph n).Connected := by
  have hreach : ∀ x : (Fin n ⊕ Fin n) ⊕ Unit, (splitApexGraph n).Reachable (.inr ()) x := by
    rintro ((i | j) | ⟨⟩)
    · exact (Adj.reachable (splitApexGraph_adj_apex_indep n () i)).trans
        (Adj.reachable (splitApexGraph_adj_indep_clique n i i))
    · exact Adj.reachable (splitApexGraph_adj_apex_indep n () j)
    · exact Reachable.refl _
  exact { preconnected := fun x y ↦ (hreach x).symm.trans (hreach y)
          nonempty := ⟨.inr ()⟩ }

/-- Monotonicity of `splitApexGraph` under `m ≤ n`. -/
theorem splitApexGraph_mono {m n : ℕ} (h : m ≤ n) :
    splitApexGraph m ⊴ splitApexGraph n := by
  let f : Fin m ↪ Fin n := Fin.castLEEmb h
  refine ⟨{
    toEmbedding := (f.sumMap f).sumMap (Function.Embedding.refl Unit)
    map_rel_iff' := fun {x y} ↦ by
      cases x with
      | inl a => cases a <;> cases y with
        | inl b => cases b <;> simp [f.injective.ne_iff]
        | inr u => cases u; simp
      | inr u => cases u; cases y with
        | inl b => cases b <;> simp
        | inr v => cases v; simp }⟩

/-- For `1 ≤ n`, $K_{2,n}$ embeds into $T_n$ via `{Sum.inl (Sum.inl 0), Sum.inr ()}` and the
independent set `Sum.inl (Sum.inr j)`. -/
theorem isIndContained_completeBipartite_splitApexGraph {n : ℕ} (hn : 1 ≤ n) :
    completeBipartiteGraph (Fin 2) (Fin n) ⊴ splitApexGraph n := by
  let i₀ : Fin n := ⟨0, hn⟩
  let φ : Fin 2 ⊕ Fin n → (Fin n ⊕ Fin n) ⊕ Unit :=
    Sum.elim (fun a : Fin 2 ↦ if a = 0 then .inl (.inl i₀) else .inr ())
      (fun b : Fin n ↦ .inl (.inr b))
  have hφ_inj : Function.Injective φ := by
    intro x y h
    rcases x with a | b <;> rcases y with a' | b'
    · by_cases ha : a = 0 <;> by_cases ha' : a' = 0
      · exact congrArg Sum.inl (ha.trans ha'.symm)
      · simp only [φ, Sum.elim_inl, ha, ha', ↓reduceIte] at h
        exact nomatch h
      · simp only [φ, Sum.elim_inl, ha, ha', ↓reduceIte] at h
        exact nomatch h
      · exact congrArg Sum.inl (Fin.ext (by omega))
    · by_cases ha : a = 0 <;>
        (simp only [φ, Sum.elim_inl, Sum.elim_inr, ha, ↓reduceIte] at h; exact nomatch h)
    · by_cases ha' : a' = 0 <;>
        (simp only [φ, Sum.elim_inl, Sum.elim_inr, ha', ↓reduceIte] at h; exact nomatch h)
    · simp only [φ, Sum.elim_inr] at h
      exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj h))
  refine ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }⟩
  intro x y
  change (splitApexGraph n).Adj (φ x) (φ y) ↔ _
  rcases x with a | b <;> rcases y with a' | b'
  · by_cases ha : a = 0 <;> by_cases ha' : a' = 0 <;>
      simp [φ, completeBipartiteGraph_adj, ha, ha']
  · by_cases ha : a = 0 <;> simp [φ, completeBipartiteGraph_adj, ha]
  · by_cases ha' : a' = 0 <;> simp [φ, completeBipartiteGraph_adj, ha']
  · simp [φ]

/-! ### 2. Canonical Forbidden Families -/

/-- Forbidden family $\{K_n, P_n, K_{1,n}^*, K_{2,n}, K_2 + nK_1, K_1 + nK_2\}$ for bounded count
of degree-$\ge 2$ vertices in connected graphs. -/
noncomputable def connectedDegTwoForbiddenFamily (n : ℕ) : FinGraphFamily :=
  {packFinGraph (⊤ : SimpleGraph (Fin n)),
   packFinGraph (pathGraph n),
   packFinGraph (pendantStarGraph n),
   packFinGraph (completeBipartiteGraph (Fin 2) (Fin n)),
   packFinGraph ((⊤ : SimpleGraph (Fin 2)).join
     ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 1)))),
   packFinGraph ((⊤ : SimpleGraph (Fin 1)).join
     ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))))}

/-- Forbidden family $\{K_n^*, P_n, K_{1,n}^*, K_{2,n}, E_2 + K_n, K_1 + nP_3, CK_n\}$ for bounded
count of vertices with $\alpha(N(v)) \ge 2$ in connected graphs. -/
noncomputable def connectedLocalIndepTwoForbiddenFamily (n : ℕ) : FinGraphFamily :=
  {packFinGraph (pendantCliqueGraph n),
   packFinGraph (pathGraph n),
   packFinGraph (pendantStarGraph n),
   packFinGraph (completeBipartiteGraph (Fin 2) (Fin n)),
   packFinGraph ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin n))),
   packFinGraph ((⊤ : SimpleGraph (Fin 1)).join ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3)),
   packFinGraph ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2)))}

/-- Forbidden family $\{K_n^*, P_n, K_{1,n}^*, K_{2,n}, CK_n, T_n\}$ for bounded count of vertices
with $c(N(v)) \ge 2$ in connected graphs. -/
noncomputable def connectedNeighborCompTwoForbiddenFamily (n : ℕ) : FinGraphFamily :=
  {packFinGraph (pendantCliqueGraph n),
   packFinGraph (pathGraph n),
   packFinGraph (pendantStarGraph n),
   packFinGraph (completeBipartiteGraph (Fin 2) (Fin n)),
   packFinGraph ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))),
   packFinGraph (splitApexGraph n)}

/-- Forbidden family $\{K_n^*, K_{1,n}^*, P_n\}$ for bounded cut-vertex ($\mathrm{adh}(v) \ge 2$)
count and bounded domination/connected-domination number in connected graphs. -/
noncomputable def connectedAdhesionTwoForbiddenFamily (n : ℕ) : FinGraphFamily :=
  {packFinGraph (pendantCliqueGraph n),
   packFinGraph (pendantStarGraph n),
   packFinGraph (pathGraph n)}

/-- Forbidden family $\{K_n, K_{1,n}\}$ for bounded maximum degree $\Delta(G)$. -/
noncomputable def maxDegreeForbiddenFamily (n : ℕ) : FinGraphFamily :=
  {packFinGraph (⊤ : SimpleGraph (Fin n)),
   packFinGraph (completeBipartiteGraph (Fin 1) (Fin n))}

/-- Forbidden family $\{K_n, K_{n,n}, nK_{1,n}\}$ for bounded count of high-degree vertices. -/
noncomputable def largeDegForbiddenFamily (n : ℕ) : FinGraphFamily :=
  {packFinGraph (⊤ : SimpleGraph (Fin n)),
   packFinGraph (completeBipartiteGraph (Fin n) (Fin n)),
   packFinGraph ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n))}

/-- Forbidden family $\{K_{n,n}, nK_{1,n}, K_n + E_n, K_n^n\}$ for bounded count of vertices with
large $\alpha(N(v))$. -/
noncomputable def largeLocalIndepForbiddenFamily (n : ℕ) : FinGraphFamily :=
  {packFinGraph (completeBipartiteGraph (Fin n) (Fin n)),
   packFinGraph ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)),
   packFinGraph ((⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin n))),
   packFinGraph ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n))}

/-- Sharp forbidden family $\{K_{n,n}, nK_{1,n}, K_n^n\}$ for bounded count of vertices with large
$c(N(v))$. -/
noncomputable def largeNeighborCompForbiddenFamily (n : ℕ) : FinGraphFamily :=
  {packFinGraph (completeBipartiteGraph (Fin n) (Fin n)),
   packFinGraph ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)),
   packFinGraph ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n))}

/-- Forbidden family $\{nK_{1,n}, K_n^n\}$ for bounded count of vertices with large adhesion. -/
noncomputable def largeAdhesionForbiddenFamily (n : ℕ) : FinGraphFamily :=
  {packFinGraph ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)),
   packFinGraph ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n))}

/-- Forbidden family $\{K_n, nP_3, nK_3, K_{1,n}^*, K_{2,n}, K_2 + nK_1, K_1 + nK_2\}$ for bounded
count of degree-$\ge 2$ vertices in general graphs. -/
noncomputable def degTwoForbiddenFamily (n : ℕ) : FinGraphFamily :=
  {packFinGraph (⊤ : SimpleGraph (Fin n)),
   packFinGraph ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3),
   packFinGraph ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 3))),
   packFinGraph (pendantStarGraph n),
   packFinGraph (completeBipartiteGraph (Fin 2) (Fin n)),
   packFinGraph ((⊤ : SimpleGraph (Fin 2)).join
     ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 1)))),
   packFinGraph ((⊤ : SimpleGraph (Fin 1)).join
     ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))))}

/-- Forbidden family $\{K_n^*, nP_3, K_{1,n}^*, K_{2,n}, E_2 + K_n, CK_n\}$ for bounded count of
vertices with $\alpha(N(v)) \ge 2$ in general graphs. -/
noncomputable def localIndepTwoForbiddenFamily (n : ℕ) : FinGraphFamily :=
  {packFinGraph (pendantCliqueGraph n),
   packFinGraph ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3),
   packFinGraph (pendantStarGraph n),
   packFinGraph (completeBipartiteGraph (Fin 2) (Fin n)),
   packFinGraph ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin n))),
   packFinGraph ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2)))}

/-- Forbidden family $\{K_n^*, nP_3, K_{1,n}^*, K_{2,n}, CK_n, T_n\}$ for bounded count of
vertices with $c(N(v)) \ge 2$ in general graphs. -/
noncomputable def neighborCompTwoForbiddenFamily (n : ℕ) : FinGraphFamily :=
  {packFinGraph (pendantCliqueGraph n),
   packFinGraph ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3),
   packFinGraph (pendantStarGraph n),
   packFinGraph (completeBipartiteGraph (Fin 2) (Fin n)),
   packFinGraph ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))),
   packFinGraph (splitApexGraph n)}

/-- Forbidden family $\{K_n^*, nP_3, K_{1,n}^*\}$ for bounded count of vertices with
$\mathrm{adh}(v) \ge 2$ in general graphs. -/
noncomputable def adhesionTwoForbiddenFamily (n : ℕ) : FinGraphFamily :=
  {packFinGraph (pendantCliqueGraph n),
   packFinGraph ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3),
   packFinGraph (pendantStarGraph n)}

lemma connectedDegTwoForbiddenFamily_def (n : ℕ) :
    connectedDegTwoForbiddenFamily n =
      {packFinGraph (⊤ : SimpleGraph (Fin n)),
       packFinGraph (pathGraph n),
       packFinGraph (pendantStarGraph n),
       packFinGraph (completeBipartiteGraph (Fin 2) (Fin n)),
       packFinGraph ((⊤ : SimpleGraph (Fin 2)).join
         ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 1)))),
       packFinGraph ((⊤ : SimpleGraph (Fin 1)).join
         ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))))} := by rfl

lemma connectedLocalIndepTwoForbiddenFamily_def (n : ℕ) :
    connectedLocalIndepTwoForbiddenFamily n =
      {packFinGraph (pendantCliqueGraph n),
       packFinGraph (pathGraph n),
       packFinGraph (pendantStarGraph n),
       packFinGraph (completeBipartiteGraph (Fin 2) (Fin n)),
       packFinGraph ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin n))),
       packFinGraph ((⊤ : SimpleGraph (Fin 1)).join ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3)),
       packFinGraph ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2)))} := by rfl

lemma connectedNeighborCompTwoForbiddenFamily_def (n : ℕ) :
    connectedNeighborCompTwoForbiddenFamily n =
      {packFinGraph (pendantCliqueGraph n),
       packFinGraph (pathGraph n),
       packFinGraph (pendantStarGraph n),
       packFinGraph (completeBipartiteGraph (Fin 2) (Fin n)),
       packFinGraph ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))),
       packFinGraph (splitApexGraph n)} := by rfl

lemma connectedAdhesionTwoForbiddenFamily_def (n : ℕ) :
    connectedAdhesionTwoForbiddenFamily n =
      {packFinGraph (pendantCliqueGraph n),
       packFinGraph (pendantStarGraph n),
       packFinGraph (pathGraph n)} := by rfl

lemma maxDegreeForbiddenFamily_def (n : ℕ) :
    maxDegreeForbiddenFamily n =
      {packFinGraph (⊤ : SimpleGraph (Fin n)),
       packFinGraph (completeBipartiteGraph (Fin 1) (Fin n))} := by rfl

lemma largeDegForbiddenFamily_def (n : ℕ) :
    largeDegForbiddenFamily n =
      {packFinGraph (⊤ : SimpleGraph (Fin n)),
       packFinGraph (completeBipartiteGraph (Fin n) (Fin n)),
       packFinGraph ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n))} := by rfl

lemma largeLocalIndepForbiddenFamily_def (n : ℕ) :
    largeLocalIndepForbiddenFamily n =
      {packFinGraph (completeBipartiteGraph (Fin n) (Fin n)),
       packFinGraph ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)),
       packFinGraph ((⊤ : SimpleGraph (Fin n)).join (⊥ : SimpleGraph (Fin n))),
       packFinGraph ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n))} := by rfl

lemma largeNeighborCompForbiddenFamily_def (n : ℕ) :
    largeNeighborCompForbiddenFamily n =
      {packFinGraph (completeBipartiteGraph (Fin n) (Fin n)),
       packFinGraph ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)),
       packFinGraph ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n))} := by rfl

lemma largeAdhesionForbiddenFamily_def (n : ℕ) :
    largeAdhesionForbiddenFamily n =
      {packFinGraph ((⊥ : SimpleGraph (Fin n)) □ completeBipartiteGraph (Fin 1) (Fin n)),
       packFinGraph ((⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ n))} := by rfl

lemma degTwoForbiddenFamily_def (n : ℕ) :
    degTwoForbiddenFamily n =
      {packFinGraph (⊤ : SimpleGraph (Fin n)),
       packFinGraph ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3),
       packFinGraph ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 3))),
       packFinGraph (pendantStarGraph n),
       packFinGraph (completeBipartiteGraph (Fin 2) (Fin n)),
       packFinGraph ((⊤ : SimpleGraph (Fin 2)).join
         ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 1)))),
       packFinGraph ((⊤ : SimpleGraph (Fin 1)).join
         ((⊥ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))))} := by rfl

lemma localIndepTwoForbiddenFamily_def (n : ℕ) :
    localIndepTwoForbiddenFamily n =
      {packFinGraph (pendantCliqueGraph n),
       packFinGraph ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3),
       packFinGraph (pendantStarGraph n),
       packFinGraph (completeBipartiteGraph (Fin 2) (Fin n)),
       packFinGraph ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin n))),
       packFinGraph ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2)))} := by rfl

lemma neighborCompTwoForbiddenFamily_def (n : ℕ) :
    neighborCompTwoForbiddenFamily n =
      {packFinGraph (pendantCliqueGraph n),
       packFinGraph ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3),
       packFinGraph (pendantStarGraph n),
       packFinGraph (completeBipartiteGraph (Fin 2) (Fin n)),
       packFinGraph ((⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin 2))),
       packFinGraph (splitApexGraph n)} := by rfl

lemma adhesionTwoForbiddenFamily_def (n : ℕ) :
    adhesionTwoForbiddenFamily n =
      {packFinGraph (pendantCliqueGraph n),
       packFinGraph ((⊥ : SimpleGraph (Fin n)) □ pathGraph 3),
       packFinGraph (pendantStarGraph n)} := by rfl

/-! ### 2b. Induced-Subgraph Monotonicity of Forbidden Graph Constructors -/

/-- Monotonicity of finite complete graphs `⊤ : SimpleGraph (Fin m)` under `m ≤ n`. -/
theorem top_fin_mono {m n : ℕ} (h : m ≤ n) :
    (⊤ : SimpleGraph (Fin m)) ⊴ (⊤ : SimpleGraph (Fin n)) :=
  ⟨{ toEmbedding := Fin.castLEEmb h
     map_rel_iff' := by simp }⟩

/-- Monotonicity of finite edgeless graphs `⊥ : SimpleGraph (Fin m)` under `m ≤ n`. -/
theorem bot_fin_mono {m n : ℕ} (h : m ≤ n) :
    (⊥ : SimpleGraph (Fin m)) ⊴ (⊥ : SimpleGraph (Fin n)) :=
  ⟨{ toEmbedding := Fin.castLEEmb h
     map_rel_iff' := by simp }⟩

/-- Monotonicity of `pendantCliqueGraph` ($K_n^*$) under `m ≤ n`. -/
theorem pendantCliqueGraph_mono {m n : ℕ} (h : m ≤ n) :
    pendantCliqueGraph m ⊴ pendantCliqueGraph n := by
  let f : Fin m ↪ Fin n := Fin.castLEEmb h
  refine ⟨{ toEmbedding := f.sumMap f
            map_rel_iff' := fun {x y} ↦ ?_ }⟩
  cases x <;> cases y <;> simp [f.injective.eq_iff, f.injective.ne_iff]

/-- Monotonicity of `pendantStarGraph` ($K_{1,n}^*$) under `m ≤ n`. -/
theorem pendantStarGraph_mono {m n : ℕ} (h : m ≤ n) :
    pendantStarGraph m ⊴ pendantStarGraph n := by
  let f : Fin m ↪ Fin n := Fin.castLEEmb h
  refine ⟨{ toEmbedding := (Function.Embedding.refl Unit).sumMap (f.sumMap f)
            map_rel_iff' := fun {x y} ↦ ?_ }⟩
  rcases x with u | (i | i) <;> rcases y with v | (j | j) <;> simp [f.injective.eq_iff]

/-- Monotonicity of `completeBipartiteGraph (Fin s) (Fin t)` in both parts. -/
theorem completeBipartiteGraph_mono {s₁ s₂ t₁ t₂ : ℕ} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    completeBipartiteGraph (Fin s₁) (Fin t₁) ⊴ completeBipartiteGraph (Fin s₂) (Fin t₂) :=
  ⟨{ toEmbedding := (Fin.castLEEmb hs).sumMap (Fin.castLEEmb ht)
     map_rel_iff' := fun {x y} ↦ by cases x <;> cases y <;> simp }⟩

/-- Induced-subgraph monotonicity of `SimpleGraph.join`. -/
theorem join_mono {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hG : G₁ ⊴ G₂) (hH : H₁ ⊴ H₂) :
    G₁.join H₁ ⊴ G₂.join H₂ :=
  let ⟨f⟩ := hG; let ⟨g⟩ := hH; ⟨Embedding.join f g⟩

/-- Induced-subgraph monotonicity of the Cartesian product `G₁ □ H₁`. -/
theorem boxProd_mono {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (hG : G₁ ⊴ G₂) (hH : H₁ ⊴ H₂) :
    (G₁ □ H₁) ⊴ (G₂ □ H₂) := by
  obtain ⟨f⟩ := hG
  obtain ⟨g⟩ := hH
  refine ⟨{ toEmbedding := f.toEmbedding.prodMap g.toEmbedding
            map_rel_iff' := fun {p₁ p₂} ↦ ?_ }⟩
  rcases p₁ with ⟨a₁, b₁⟩
  rcases p₂ with ⟨a₂, b₂⟩
  simp [boxProd_adj, f.map_rel_iff, g.map_rel_iff, f.injective.eq_iff, g.injective.eq_iff]

/-! ### 3. Bounded Maximum Degree Characterization -/

/-- A family $\mathcal{H}$ has uniformly bounded maximum degree $\Delta(G) \le c$ across all finite
$\mathcal{H}$-free graphs `G` if and only if $\mathcal{H} \le \{K_n, K_{1,n}\}$ for some `n ≥ 1`. -/
theorem bounded_maxDegree_iff.{u} (ℋ : FinGraphFamily) :
    (∃ c : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsFamilyFree ℋ G → G.maxDegree ≤ c) ↔
      ∃ n : ℕ, 1 ≤ n ∧ FamilyLe ℋ (maxDegreeForbiddenFamily n) := by
  constructor
  · rintro ⟨c, hc⟩
    let n := c + 2
    refine ⟨n, by omega, ?_⟩
    rw [maxDegreeForbiddenFamily_def, familyLe_insert_right, familyLe_singleton_right]
    constructor
    · refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
      classical
      let G₀ := uliftGraph.{u} (⊤ : SimpleGraph (Fin n))
      have e₀ : G₀ ≃g (⊤ : SimpleGraph (Fin n)) := uliftGraphIso.{u} _
      have hle := hc G₀ ((isFamilyFree_congr e₀).mpr hfree)
      rw [e₀.maxDegree_eq, maxDegree_top, Fintype.card_fin] at hle
      omega
    · refine exists_mem_isIndContained_of_not_isFamilyFree fun hfree ↦ ?_
      classical
      let B := completeBipartiteGraph (Fin 1) (Fin n)
      let G₁ := uliftGraph.{u} B
      have e₁ : G₁ ≃g B := uliftGraphIso.{u} B
      have hle := hc G₁ ((isFamilyFree_congr e₁).mpr hfree)
      rw [e₁.maxDegree_eq] at hle
      have hdeg : n ≤ B.degree (Sum.inl 0) := by
        rw [← card_neighborFinset_eq_degree]
        have hsub : Finset.univ.map (Function.Embedding.inr : Fin n ↪ Fin 1 ⊕ Fin n) ⊆
            B.neighborFinset (Sum.inl 0) := by
          intro x hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
          rw [Function.Embedding.inr_apply, mem_neighborFinset]
          simp [B]
        simpa using Finset.card_le_card hsub
      have hmax := B.degree_le_maxDegree (Sum.inl 0)
      omega
  · rintro ⟨n, _, hle⟩
    refine ⟨cliqueRamsey n n, fun {V} _ G _ hfree ↦ ?_⟩
    classical
    have hfreeM : IsFamilyFree (maxDegreeForbiddenFamily n) G := hle.isFamilyFree hfree
    have hK : G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin n)) :=
      hfreeM.free_of_mem_pack (by simp [maxDegreeForbiddenFamily_def])
    have hS : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 1) (Fin n)) :=
      hfreeM.free_of_mem_pack (by simp [maxDegreeForbiddenFamily_def])
    refine G.maxDegree_le_of_forall_degree_le _ fun v ↦ ?_
    by_contra hgt
    push Not at hgt
    have hcard : cliqueRamsey n n ≤ Fintype.card (G.neighborSet v) := by
      rw [card_neighborSet_eq_degree]
      omega
    let embN : Fin (cliqueRamsey n n) ↪ V :=
      (Fin.castLEEmb hcard).trans
        ((Fintype.equivFin (G.neighborSet v)).symm.toEmbedding.trans
          (Function.Embedding.subtype _))
    have hembN_adj : ∀ k, G.Adj v (embN k) := fun k ↦
      ((Fintype.equivFin (G.neighborSet v)).symm (Fin.castLEEmb hcard k)).2
    rcases exists_clique_or_indep_of_cliqueRamsey G n n embN with ⟨f, hf⟩ | ⟨g, hg⟩
    · refine hK ⟨{
        toFun := fun i ↦ embN (f i)
        inj' := fun i j h ↦ f.injective (embN.injective h)
        map_rel_iff' := fun {i j} ↦
          ⟨fun hadj heq ↦ G.ne_of_adj hadj (congrArg (fun t ↦ embN (f t)) heq),
           fun hij ↦ hf i j hij⟩ }⟩
    · let φ : Fin 1 ⊕ Fin n → V := Sum.elim (fun _ ↦ v) (fun i ↦ embN (g i))
      have hφ_inj : Function.Injective φ := fun x y h ↦ by
        rcases x with a | i <;> rcases y with b | j
        · exact congrArg Sum.inl (Subsingleton.elim a b)
        · exact absurd h (G.ne_of_adj (hembN_adj (g j)))
        · exact absurd h.symm (G.ne_of_adj (hembN_adj (g i)))
        · exact congrArg Sum.inr (g.injective (embN.injective h))
      refine hS ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }⟩
      intro x y
      change G.Adj (φ x) (φ y) ↔ _
      rcases x with a | i <;> rcases y with b | j
      · simp [φ]
      · simp [φ, hembN_adj (g j)]
      · simp [φ, adj_comm, hembN_adj (g i)]
      · simp only [φ, Sum.elim_inr, completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr,
          Bool.false_eq_true, false_and, and_false, or_self, iff_false]
        by_cases hij : i = j
        · subst hij; exact G.loopless.irrefl _
        · exact hg i j hij

end Papers.arxiv_2305_01909
