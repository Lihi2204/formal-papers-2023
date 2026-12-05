module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenglin Fan, Ping Li, Hanyu Peng, "Faster
   Algorithms for Generalized Mean Densest Subgraph Problem", arXiv:2310.11377,
   https://arxiv.org/abs/2310.11377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11377.Structural

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Standard Peeling (`SIMPEEL`) and Generalized Peeling (`GENPEEL`)

This module formalizes Section 4.1 (`main.tex:430-464`), Algorithm 1 (`\label{alg:SIMPEEL}`,
`main.tex:473-488`), and Algorithm 2 (`\label{alg:genpeel}`, `main.tex:493-507`) of Chenglin Fan,
Ping Li, and Hanyu Peng, *"Faster Algorithms for Generalized Mean Densest Subgraph Problem"*
(`arXiv:2310.11377`).

## Main definitions

- `IsPeelingTrace`: relational specification of single-vertex greedy peeling under any score
  function `score : Finset V → V → ℝ`, accommodating arbitrary tie-breaking.
- `IsSimPeelTrace`, `IsSimPeelOutput`, `simpeel`: Algorithm 1 (`SIMPEEL`, Charikar 2000),
  repeatedly peeling a minimum-degree vertex.
- `IsGenPeelTrace`, `IsGenPeelOutput`, `genpeel`: Algorithm 2 (`GENPEEL`, Veldt et al. 2021),
  repeatedly peeling a vertex minimizing `Δ_v(S)`.

## Main results

- `lemma_success` (Lemma 4.1, `main.tex:438-464`, generalized to
  `0 < p ≤ 1`): any valid `SIMPEEL` output `S'` satisfies `2 * f_p(S') ≥ f_p(T)` and
  `2^(1/p) * M_p(S') ≥ M_p(T)` for every subgraph `T`.
- `simpeel_approx`: concrete specialization of Lemma 4.1 to `simpeel G p`.
- `genpeel_approx` (Algorithm 2 output specification, `main.tex:498`): for `p ≥ 1`, any valid
  `GENPEEL` output `S'` satisfies `(p + 1) * f_p(S') ≥ f_p(T)` and
  `(p + 1)^(1/p) * M_p(S') ≥ M_p(T)` for every subgraph `T`.
-/

public section

namespace Papers.arxiv_2310_11377

variable {V : Type*}

section GenericPeeling

/-- A valid single-vertex peeling trace of a finite vertex type `V` guided by a score function
`score : Finset V → V → ℝ`: starts at `S_0 = Finset.univ` and performs `|V|` steps, each
removing a vertex minimizing `score S_i v` over `v ∈ S_i`. -/
def IsPeelingTrace [Fintype V] (score : Finset V → V → ℝ) (seq : List (Finset V)) : Prop :=
  seq.length = Fintype.card V + 1 ∧
  seq[0]? = some Finset.univ ∧
  ∀ (i : ℕ) (hi : i + 1 < seq.length),
    ∃ v ∈ seq[i],
      (∀ u ∈ seq[i], score seq[i] v ≤ score seq[i] u) ∧
      (∀ w : V, w ∈ seq[i + 1] ↔ w ∈ seq[i] ∧ w ≠ v)

/-- `S'` is a valid output of peeling under `score` with objective `f_p` if there exists a valid
peeling trace containing `S'` such that `S'` maximizes `f_p` over the trace. -/
def IsPeelingOutput [Fintype V] (G : SimpleGraph V) (score : Finset V → V → ℝ)
    (p : ℝ) (S' : Finset V) : Prop :=
  ∃ seq : List (Finset V),
    IsPeelingTrace score seq ∧ S' ∈ seq ∧
    ∀ S ∈ seq, pPowerDensity G p S ≤ pPowerDensity G p S'

private lemma card_of_isPeelingTrace [Fintype V] {score : Finset V → V → ℝ}
    {seq : List (Finset V)} (ht : IsPeelingTrace score seq) :
    ∀ (i : ℕ) (hi : i < seq.length), (seq[i]).card = Fintype.card V - i := by
  classical
  intro i
  induction i with
  | zero =>
    intro hi
    have h0 : seq[0] = Finset.univ := by
      have hget := ht.2.1
      rw [List.getElem?_eq_getElem hi] at hget
      exact Option.some.inj hget
    simp [h0]
  | succ i ih =>
    intro hi
    have hi0 : i < seq.length := Nat.lt_of_succ_lt hi
    obtain ⟨v, hv, -, hstep⟩ := ht.2.2 i hi
    have herase : seq[i + 1] = seq[i].erase v := by
      ext w
      rw [hstep w, Finset.mem_erase, and_comm]
    rw [herase, Finset.card_erase_of_mem hv, ih hi0]
    omega

private lemma last_eq_empty_of_isPeelingTrace [Fintype V] {score : Finset V → V → ℝ}
    {seq : List (Finset V)} (ht : IsPeelingTrace score seq) :
    seq[Fintype.card V]'(by rw [ht.1]; omega) = ∅ := by
  have hcard := card_of_isPeelingTrace ht (Fintype.card V) (by rw [ht.1]; omega)
  rw [Nat.sub_self] at hcard
  exact Finset.card_eq_zero.mp hcard

private lemma exists_first_removed_of_isPeelingTrace [Fintype V] {score : Finset V → V → ℝ}
    {seq : List (Finset V)} (ht : IsPeelingTrace score seq)
    {T : Finset V} (hTne : T.Nonempty) :
    ∃ (k : ℕ) (hk : k < seq.length) (v : V),
      v ∈ T ∧ T ⊆ seq[k] ∧ ∀ u ∈ seq[k], score seq[k] v ≤ score seq[k] u := by
  classical
  have hlen : seq.length = Fintype.card V + 1 := ht.1
  have h0 : T ⊆ seq[0]'(by omega) := by
    have hget := ht.2.1
    rw [List.getElem?_eq_getElem (by omega : 0 < seq.length)] at hget
    rw [Option.some.inj hget]
    exact Finset.subset_univ T
  have hlast : ¬ T ⊆ seq[Fintype.card V]'(by omega) := by
    rw [last_eq_empty_of_isPeelingTrace ht]
    intro hsub
    obtain ⟨x, hx⟩ := hTne
    exact Finset.notMem_empty x (hsub hx)
  let P : ℕ → Prop := fun m ↦ ∃ hm : m < seq.length, ¬ T ⊆ seq[m]
  have hex : ∃ m, P m := ⟨Fintype.card V, by omega, hlast⟩
  let m := Nat.find hex
  have hm_spec : P m := Nat.find_spec hex
  obtain ⟨hm_lt, hm_not⟩ := hm_spec
  have hm_pos : 0 < m := by
    by_contra hzero
    have hm0 : m = 0 := by omega
    exact hm_not (by simpa [hm0] using h0)
  let k := m - 1
  have hk_succ : k + 1 = m := by omega
  have hk_lt : k < seq.length := by omega
  have hk_sub : T ⊆ seq[k] := by
    by_contra hnot
    have hmin := Nat.find_min hex (show k < m by omega)
    exact hmin ⟨hk_lt, hnot⟩
  obtain ⟨v, -, hvmin, hstep⟩ := ht.2.2 k (by omega)
  have hvT : v ∈ T := by
    by_contra hvnot
    apply hm_not
    intro w hwT
    have hw_k : w ∈ seq[k] := hk_sub hwT
    have hw_ne : w ≠ v := fun h ↦ hvnot (h ▸ hwT)
    have hw_next : w ∈ seq[k + 1]'(by omega) := (hstep w).mpr ⟨hw_k, hw_ne⟩
    simpa [hk_succ] using hw_next
  exact ⟨k, hk_lt, v, hvT, hk_sub, hvmin⟩

private noncomputable def buildPeelingTraceAux [DecidableEq V] (score : Finset V → V → ℝ) :
    (k : ℕ) → (S : Finset V) → S.card = k → List (Finset V)
  | 0, S, _ => [S]
  | k + 1, S, hcard =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let v := Classical.choose (Finset.exists_min_image S (score S) hne)
    have hv : v ∈ S := (Classical.choose_spec (Finset.exists_min_image S (score S) hne)).1
    have hcard' : (S.erase v).card = k := by
      rw [Finset.card_erase_of_mem hv, hcard]
      omega
    S :: buildPeelingTraceAux score k (S.erase v) hcard'

private lemma buildPeelingTraceAux_length [DecidableEq V] (score : Finset V → V → ℝ) :
    ∀ (k : ℕ) (S : Finset V) (hcard : S.card = k),
      (buildPeelingTraceAux score k S hcard).length = k + 1
  | 0, S, _ => rfl
  | k + 1, S, hcard => by
    simp only [buildPeelingTraceAux, List.length_cons]
    rw [buildPeelingTraceAux_length score k]

private lemma buildPeelingTraceAux_head [DecidableEq V] (score : Finset V → V → ℝ) :
    ∀ (k : ℕ) (S : Finset V) (hcard : S.card = k),
      (buildPeelingTraceAux score k S hcard)[0]? = some S
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

private lemma buildPeelingTraceAux_step [DecidableEq V] (score : Finset V → V → ℝ) :
    ∀ (k : ℕ) (S : Finset V) (hcard : S.card = k) (i : ℕ)
      (hi : i + 1 < (buildPeelingTraceAux score k S hcard).length),
      ∃ v ∈ (buildPeelingTraceAux score k S hcard)[i],
        (∀ u ∈ (buildPeelingTraceAux score k S hcard)[i],
          score (buildPeelingTraceAux score k S hcard)[i] v ≤
            score (buildPeelingTraceAux score k S hcard)[i] u) ∧
        (∀ w : V, w ∈ (buildPeelingTraceAux score k S hcard)[i + 1] ↔
          w ∈ (buildPeelingTraceAux score k S hcard)[i] ∧ w ≠ v)
  | 0, _, _, i, hi => by
    simp [buildPeelingTraceAux] at hi
  | k + 1, S, hcard, 0, hi => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let spec := Classical.choose_spec (Finset.exists_min_image S (score S) hne)
    let v := Classical.choose (Finset.exists_min_image S (score S) hne)
    have hv : v ∈ S := spec.1
    have hcard' : (S.erase v).card = k := by
      rw [Finset.card_erase_of_mem hv, hcard]
      omega
    have hnext :
        (buildPeelingTraceAux score (k + 1) S hcard)[1]'(by omega) = S.erase v := by
      simp only [buildPeelingTraceAux, List.getElem_cons_succ]
      have h0 := buildPeelingTraceAux_head score k (S.erase v) hcard'
      have hlt : 0 < (buildPeelingTraceAux score k (S.erase v) hcard').length := by
        rw [buildPeelingTraceAux_length]; omega
      rw [List.getElem?_eq_getElem hlt] at h0
      exact Option.some.inj h0
    refine ⟨v, ?_, ?_, ?_⟩
    · simpa [buildPeelingTraceAux] using hv
    · simpa [buildPeelingTraceAux] using spec.2
    · intro w
      rw [hnext]
      simp only [buildPeelingTraceAux, List.getElem_cons_zero, Finset.mem_erase, and_comm]
  | k + 1, S, hcard, i + 1, hi => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let v := Classical.choose (Finset.exists_min_image S (score S) hne)
    have hv : v ∈ S := (Classical.choose_spec (Finset.exists_min_image S (score S) hne)).1
    have hcard' : (S.erase v).card = k := by
      rw [Finset.card_erase_of_mem hv, hcard]
      omega
    have hi' : i + 1 < (buildPeelingTraceAux score k (S.erase v) hcard').length := by
      rw [buildPeelingTraceAux_length] at hi ⊢
      omega
    simpa only [buildPeelingTraceAux, List.getElem_cons_succ] using
      buildPeelingTraceAux_step score k (S.erase v) hcard' i hi'

/-- Concrete deterministic peeling trace for any finite vertex type and score function. -/
noncomputable def peelingTrace [Fintype V] (score : Finset V → V → ℝ) : List (Finset V) :=
  let _ : DecidableEq V := Classical.decEq V
  buildPeelingTraceAux score (Fintype.card V) Finset.univ Finset.card_univ

/-- `peelingTrace` satisfies `IsPeelingTrace`. -/
theorem peelingTrace_isPeelingTrace [Fintype V] (score : Finset V → V → ℝ) :
    IsPeelingTrace score (peelingTrace score) := by
  let _ : DecidableEq V := Classical.decEq V
  exact ⟨buildPeelingTraceAux_length score (Fintype.card V) Finset.univ Finset.card_univ,
    buildPeelingTraceAux_head score (Fintype.card V) Finset.univ Finset.card_univ,
    buildPeelingTraceAux_step score (Fintype.card V) Finset.univ Finset.card_univ⟩

/-- Select a subgraph maximizing `pPowerDensity G p` from a nonempty list of candidate subgraphs. -/
noncomputable def bestSubgraph (G : SimpleGraph V) (p : ℝ) : List (Finset V) → Finset V
  | [] => ∅
  | [S] => S
  | S :: rest =>
    let best := bestSubgraph G p rest
    let _ : Decidable (pPowerDensity G p best ≤ pPowerDensity G p S) := Classical.propDecidable _
    if pPowerDensity G p best ≤ pPowerDensity G p S then S else best

/-- `bestSubgraph` belongs to any nonempty candidate list. -/
theorem bestSubgraph_mem (G : SimpleGraph V) (p : ℝ) :
    ∀ {l : List (Finset V)}, l ≠ [] → bestSubgraph G p l ∈ l
  | [], h => absurd rfl h
  | [S], _ => by simp [bestSubgraph]
  | S :: T :: rest, _ => by
    classical
    simp only [bestSubgraph]
    split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem S (bestSubgraph_mem G p (List.cons_ne_nil T rest))

/-- `bestSubgraph` maximizes `pPowerDensity G p` over the candidate list. -/
theorem le_pPowerDensity_bestSubgraph (G : SimpleGraph V) (p : ℝ) :
    ∀ {l : List (Finset V)} {S : Finset V},
      S ∈ l → pPowerDensity G p S ≤ pPowerDensity G p (bestSubgraph G p l)
  | [], _, h => absurd h List.not_mem_nil
  | [A], S, h => by
    simp only [List.mem_singleton] at h
    subst h
    simp [bestSubgraph]
  | A :: B :: rest, S, h => by
    classical
    simp only [bestSubgraph]
    rcases List.mem_cons.mp h with rfl | hrest
    · split_ifs with hcmp
      · exact le_rfl
      · exact le_of_lt (lt_of_not_ge hcmp)
    · have ih := le_pPowerDensity_bestSubgraph G p hrest
      split_ifs with hcmp
      · exact le_trans ih hcmp
      · exact ih

end GenericPeeling

section SimPeel

/-- Relational trace specification for Algorithm 1 (`SIMPEEL`,
`main.tex:473-488`): repeatedly removes a minimum-degree vertex. -/
def IsSimPeelTrace [Fintype V] (G : SimpleGraph V) (seq : List (Finset V)) : Prop :=
  IsPeelingTrace (fun S v ↦ (inducedDegree G S v : ℝ)) seq

/-- Relational output specification for Algorithm 1 (`SIMPEEL`, `main.tex:473-488`):
returns a subgraph maximizing `f_p` along a valid `SIMPEEL` trace. -/
def IsSimPeelOutput [Fintype V] (G : SimpleGraph V) (p : ℝ) (S' : Finset V) : Prop :=
  IsPeelingOutput G (fun S v ↦ (inducedDegree G S v : ℝ)) p S'

/-- Concrete deterministic `SIMPEEL` algorithm (Algorithm 1, `main.tex:473-488`). -/
noncomputable def simpeel [Fintype V] (G : SimpleGraph V) (p : ℝ) : Finset V :=
  bestSubgraph G p (peelingTrace (fun S v ↦ (inducedDegree G S v : ℝ)))

/-- `simpeel G p` satisfies `IsSimPeelOutput G p`. -/
theorem simpeel_isSimPeelOutput [Fintype V] (G : SimpleGraph V) (p : ℝ) :
    IsSimPeelOutput G p (simpeel G p) := by
  let score : Finset V → V → ℝ := fun S v ↦ (inducedDegree G S v : ℝ)
  have ht := peelingTrace_isPeelingTrace score
  have hne : peelingTrace score ≠ [] := by
    intro hemp
    have := ht.1
    simp [hemp] at this
  exact ⟨peelingTrace score, ht, bestSubgraph_mem G p hne,
    fun _ hS ↦ le_pPowerDensity_bestSubgraph G p hS⟩

/-- Lemma 4.1 (`\label{lem:success}`, `main.tex:438-464`), `f_p` part (generalized to `0 < p ≤ 1`):
for any `0 < p ≤ 1`, any valid `SIMPEEL` output `S'` yields a `2`-approximation to the
`p`-th-power degree objective `f_p`. -/
theorem lemma_success_pPowerDensity [Fintype V] {G : SimpleGraph V} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {S' : Finset V} (hS' : IsSimPeelOutput G p S') (U : Finset V) :
    pPowerDensity G p U ≤ 2 * pPowerDensity G p S' := by
  obtain ⟨T, hT⟩ := exists_isOptimalPPowerSubgraph G p
  suffices hopt : pPowerDensity G p T ≤ 2 * pPowerDensity G p S' by
    exact le_trans (hT.le U) hopt
  by_cases hTne : T.Nonempty
  · obtain ⟨seq, hseq, -, hbest⟩ := hS'
    obtain ⟨k, hk, v, hvT, hTsub, hvmin⟩ :=
      exists_first_removed_of_isPeelingTrace hseq hTne
    let Sk := seq[k]
    have hvSk : v ∈ Sk := hTsub hvT
    have hSk_ne : Sk.Nonempty := ⟨v, hvSk⟩
    have hdeg_le : ∀ u ∈ Sk, (inducedDegree G T v : ℝ) ^ p ≤ (inducedDegree G Sk u : ℝ) ^ p := by
      intro u hu
      have h1 : (inducedDegree G T v : ℝ) ≤ (inducedDegree G Sk v : ℝ) := by
        exact_mod_cast inducedDegree_mono hTsub
      have h2 : (inducedDegree G Sk v : ℝ) ≤ (inducedDegree G Sk u : ℝ) := hvmin u hu
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (le_trans h1 h2) (le_of_lt hp0)
    have hSk_ge : (inducedDegree G T v : ℝ) ^ p ≤ pPowerDensity G p Sk := by
      rw [pPowerDensity_eq_sum_div]
      have hcard : (0 : ℝ) < (Sk.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hSk_ne
      rw [le_div_iff₀ hcard]
      calc
        (inducedDegree G T v : ℝ) ^ p * (Sk.card : ℝ)
            = ∑ _u ∈ Sk, (inducedDegree G T v : ℝ) ^ p := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ Sk, (inducedDegree G Sk u : ℝ) ^ p := Finset.sum_le_sum hdeg_le
    have hbound : pPowerDensity G p T / 2 ≤ (inducedDegree G T v : ℝ) ^ p :=
      lemma_bound hp0 hp1 hT hvT
    have hSk_le_S' : pPowerDensity G p Sk ≤ pPowerDensity G p S' :=
      hbest Sk (List.getElem_mem hk)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hTne, pPowerDensity_empty]
    have hnn := pPowerDensity_nonneg G p S'
    linarith

/-- Lemma 4.1 (`\label{lem:success}`, `main.tex:438-464`), combined `f_p` and `M_p` statement
(generalized to `0 < p ≤ 1`): applying `SIMPEEL` yields a `2`-approximation for `f_p` and a
`2^(1/p)`-approximation for `M_p`. -/
theorem lemma_success [Fintype V] {G : SimpleGraph V} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {S' : Finset V} (hS' : IsSimPeelOutput G p S') (U : Finset V) :
    pPowerDensity G p U ≤ 2 * pPowerDensity G p S' ∧
      pDensity G p U ≤ (2 : ℝ) ^ (1 / p) * pDensity G p S' := by
  have hfp := lemma_success_pPowerDensity hp0 hp1 hS' U
  exact ⟨hfp, pDensity_approx_of_pPowerDensity_approx hp0 (by norm_num) hfp⟩

/-- Concrete specialization of Lemma 4.1 to `simpeel G p`. -/
theorem simpeel_approx [Fintype V] (G : SimpleGraph V) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (U : Finset V) :
    pPowerDensity G p U ≤ 2 * pPowerDensity G p (simpeel G p) ∧
      pDensity G p U ≤ (2 : ℝ) ^ (1 / p) * pDensity G p (simpeel G p) :=
  lemma_success hp0 hp1 (simpeel_isSimPeelOutput G p) U

end SimPeel

section GenPeel

/-- Relational trace specification for Algorithm 2 (`GENPEEL`,
`main.tex:493-507`, Veldt et al. 2021): repeatedly removes a vertex minimizing `Δ_v(S)`. -/
def IsGenPeelTrace [Fintype V] (G : SimpleGraph V) (p : ℝ) (seq : List (Finset V)) : Prop :=
  IsPeelingTrace (fun S v ↦ lossValue G p S v) seq

/-- Relational output specification for Algorithm 2 (`GENPEEL`, `main.tex:493-507`). -/
def IsGenPeelOutput [Fintype V] (G : SimpleGraph V) (p : ℝ) (S' : Finset V) : Prop :=
  IsPeelingOutput G (fun S v ↦ lossValue G p S v) p S'

/-- Concrete deterministic `GENPEEL` algorithm (Algorithm 2, `main.tex:493-507`). -/
noncomputable def genpeel [Fintype V] (G : SimpleGraph V) (p : ℝ) : Finset V :=
  bestSubgraph G p (peelingTrace (fun S v ↦ lossValue G p S v))

/-- `genpeel G p` satisfies `IsGenPeelOutput G p`. -/
theorem genpeel_isGenPeelOutput [Fintype V] (G : SimpleGraph V) (p : ℝ) :
    IsGenPeelOutput G p (genpeel G p) := by
  let score : Finset V → V → ℝ := fun S v ↦ lossValue G p S v
  have ht := peelingTrace_isPeelingTrace score
  have hne : peelingTrace score ≠ [] := by
    intro hemp
    have := ht.1
    simp [hemp] at this
  exact ⟨peelingTrace score, ht, bestSubgraph_mem G p hne,
    fun _ hS ↦ le_pPowerDensity_bestSubgraph G p hS⟩

/-- Algorithm 2 (`\label{alg:genpeel}`, `main.tex:498`, Veldt et al. 2021) approximation guarantee:
for `p ≥ 1`, any valid `GENPEEL` output `S'` satisfies `(p + 1) * f_p(S') ≥ f_p(U)` and
`(p + 1)^(1/p) * M_p(S') ≥ M_p(U)` for every subgraph `U`. -/
theorem genpeel_approx [Fintype V] {G : SimpleGraph V} {p : ℝ} (hp : 1 ≤ p)
    {S' : Finset V} (hS' : IsGenPeelOutput G p S') (U : Finset V) :
    pPowerDensity G p U ≤ (p + 1) * pPowerDensity G p S' ∧
      pDensity G p U ≤ (p + 1) ^ (1 / p) * pDensity G p S' := by
  have hp0 : 0 < p := by linarith
  suffices hfp : pPowerDensity G p U ≤ (p + 1) * pPowerDensity G p S' by
    exact ⟨hfp, pDensity_approx_of_pPowerDensity_approx hp0 (by linarith) hfp⟩
  obtain ⟨T, hT⟩ := exists_isOptimalPPowerSubgraph G p
  suffices hopt : pPowerDensity G p T ≤ (p + 1) * pPowerDensity G p S' by
    exact le_trans (hT.le U) hopt
  by_cases hTne : T.Nonempty
  · obtain ⟨seq, hseq, -, hbest⟩ := hS'
    obtain ⟨k, hk, v, hvT, hTsub, hvmin⟩ :=
      exists_first_removed_of_isPeelingTrace hseq hTne
    let Sk := seq[k]
    have hvSk : v ∈ Sk := hTsub hvT
    have hSk_ne : Sk.Nonempty := ⟨v, hvSk⟩
    have hcard : (0 : ℝ) < (Sk.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hSk_ne
    have hle_loss : ∀ u ∈ Sk, pPowerDensity G p T ≤ lossValue G p Sk u := fun u hu ↦
      le_trans (lemma_p_pos hp0 hT hvT)
        (le_trans (lossValue_mono_subset hp hTsub v) (hvmin u hu))
    have hsum :
        (Sk.card : ℝ) * pPowerDensity G p T ≤ (p + 1) * ((Sk.card : ℝ) * pPowerDensity G p Sk) := by
      calc
        (Sk.card : ℝ) * pPowerDensity G p T
            = ∑ _u ∈ Sk, pPowerDensity G p T := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Sk, lossValue G p Sk u := Finset.sum_le_sum hle_loss
        _ ≤ (p + 1) * ∑ u ∈ Sk, (inducedDegree G Sk u : ℝ) ^ p := sum_lossValue_le hp G Sk
        _ = (p + 1) * ((Sk.card : ℝ) * pPowerDensity G p Sk) := by
          rw [mul_comm (Sk.card : ℝ), pPowerDensity_mul_card hSk_ne]
    have hSk_bound : pPowerDensity G p T ≤ (p + 1) * pPowerDensity G p Sk := by
      have hmul : (Sk.card : ℝ) * pPowerDensity G p T ≤
          (Sk.card : ℝ) * ((p + 1) * pPowerDensity G p Sk) := by linarith
      exact le_of_mul_le_mul_left hmul hcard
    have hSk_le_S' : pPowerDensity G p Sk ≤ pPowerDensity G p S' :=
      hbest Sk (List.getElem_mem hk)
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hTne, pPowerDensity_empty]
    have hnn := pPowerDensity_nonneg G p S'
    nlinarith

end GenPeel

end Papers.arxiv_2310_11377
