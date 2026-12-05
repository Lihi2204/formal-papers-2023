module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasish Pattanayak, Andrzej Pelc,
   "Deterministic Treasure Hunt and Rendezvous in Arbitrary Connected Graphs", arXiv:2310.01136,
   https://arxiv.org/abs/2310.01136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Model and Terminology for Treasure Hunt and Rendezvous

Core definitions from Section 1.2 ("The model and the problems") and Section 1.3 ("Terminology")
of Pattanayak and Pelc, *Deterministic Treasure Hunt and Rendezvous in Arbitrary Connected Graphs*
(`arXiv:2310.01136`).

## Main definitions

- `Papers.arxiv_2310_01136.PortGraph`: Undirected port-labeled multigraphs allowing self-loops,
  parallel edges, and finite or countably infinite node degrees (`ℕ∞`).
- `Papers.arxiv_2310_01136.PortGraph.ValidPath`, `revPath`, `Connected`: Finite port-number
  paths, reverse paths, and graph connectivity.
- `Papers.arxiv_2310_01136.pathType`, `pairVal`, `PortGraph.character`, `PortGraph.weight`,
  `PortGraph.symWeight`: Path type `τ(π) = (m, δ)`, pair value `val(x, y) = y 2^y x^y`,
  character `c(u, v)`, weight `w(u, v)`, and symmetric weight `W(u, v) = max(w(u, v), w(v, u))`.
- `Papers.arxiv_2310_01136.TreasureHuntAlg`, `IsUniversalTreasureHunt`: Deterministic mobile
  agent model and universality for treasure hunt.
- `Papers.arxiv_2310_01136.RendezvousAlg`, `MeetAt`, `IsUniversalRendezvous`: Deterministic
  synchronous mobile agent model and universality for rendezvous.
-/

public section

namespace Papers.arxiv_2310_01136

universe u v

/-! ### Port-labeled undirected multigraphs -/

/-- An undirected port-labeled graph (allowing self-loops, parallel edges, and finite or
countably infinite node degrees). Port numbers at a node of finite degree `d` are `1, ..., d`,
and at a node of infinite degree (`⊤`) are all positive integers. -/
@[ext]
public structure PortGraph (V : Type u) where
  /-- Degree of each vertex (`⊤` denotes countably infinite degree). -/
  deg : V → ℕ∞
  /-- Following port `p` at vertex `v` returns `some (u, q)` where `u` is the endpoint and `q`
  is the entry port at `u`, or `none` if port `p` is unavailable at `v`. -/
  step : V → ℕ → Option (V × ℕ)
  /-- Valid ports at `v` are precisely the positive integers `1 ≤ p ≤ deg v`. -/
  step_isSome_iff : ∀ v p, (step v p).isSome ↔ 1 ≤ p ∧ (p : ℕ∞) ≤ deg v
  /-- Undirected edge involution: traversing port `p` at `v` into `(u, q)` implies port `q` at
  `u` traverses back into `(v, p)`. -/
  step_symm : ∀ v p u q, step v p = some (u, q) → step u q = some (v, p)

namespace PortGraph

variable {V : Type u} (G : PortGraph V)

/-- A valid port `p` at `v` satisfies `1 ≤ p` and `(p : ℕ∞) ≤ G.deg v`. -/
public theorem step_eq_some_bounds {v u : V} {p q : ℕ}
    (h : G.step v p = some (u, q)) :
    (1 ≤ p ∧ (p : ℕ∞) ≤ G.deg v) ∧ (1 ≤ q ∧ (q : ℕ∞) ≤ G.deg u) := by
  have hp : (G.step v p).isSome := by simp [h]
  have hq : (G.step u q).isSome := by simp [G.step_symm v p u q h]
  exact ⟨(G.step_isSome_iff v p).1 hp, (G.step_isSome_iff u q).1 hq⟩

/-- If `1 ≤ p` and `(p : ℕ∞) ≤ G.deg v`, then port `p` leads to some neighbor and entry port. -/
public theorem exists_step_of_le_deg {v : V} {p : ℕ} (hp1 : 1 ≤ p) (hpd : (p : ℕ∞) ≤ G.deg v) :
    ∃ u q, G.step v p = some (u, q) := by
  have hsome : (G.step v p).isSome := (G.step_isSome_iff v p).2 ⟨hp1, hpd⟩
  cases h : G.step v p with
  | none => simp [h] at hsome
  | some wq => exact ⟨wq.1, wq.2, rfl⟩

/-- Follow a sequence of port numbers from `u`, returning the terminal vertex if every port is
available along the way. -/
public def followPath : V → List ℕ → Option V
  | u, [] => some u
  | u, p :: ps =>
    match G.step u p with
    | none => none
    | some (w, _) => followPath w ps

@[simp]
public theorem followPath_nil (u : V) : G.followPath u [] = some u := by rfl

@[simp]
public theorem followPath_cons (u : V) (p : ℕ) (ps : List ℕ) :
    G.followPath u (p :: ps) =
      match G.step u p with
      | none => none
      | some (w, _) => G.followPath w ps := by rfl

/-- `G.ValidPath u π v` asserts that port sequence `π` is valid from `u` and ends at `v`. -/
public def ValidPath (u : V) (π : List ℕ) (v : V) : Prop :=
  G.followPath u π = some v

@[simp]
public theorem validPath_nil_iff (u v : V) : G.ValidPath u [] v ↔ u = v := by
  simp [ValidPath]

public theorem validPath_cons_iff {u v : V} {p : ℕ} {ps : List ℕ} :
    G.ValidPath u (p :: ps) v ↔ ∃ w q, G.step u p = some (w, q) ∧ G.ValidPath w ps v := by
  unfold ValidPath
  simp only [followPath_cons]
  constructor
  · intro h
    cases hs : G.step u p with
    | none => simp [hs] at h
    | some wq =>
      simp only [hs] at h
      exact ⟨wq.1, wq.2, rfl, h⟩
  · rintro ⟨w, q, hs, hps⟩
    simp [hs, hps]

public theorem validPath_append_iff {u v : V} {π₁ π₂ : List ℕ} :
    G.ValidPath u (π₁ ++ π₂) v ↔ ∃ w, G.ValidPath u π₁ w ∧ G.ValidPath w π₂ v := by
  induction π₁ generalizing u with
  | nil => simp
  | cons p ps ih =>
    simp only [List.cons_append, validPath_cons_iff]
    constructor
    · rintro ⟨w, q, hs, hrest⟩
      rcases (ih.1 hrest) with ⟨z, hz1, hz2⟩
      exact ⟨z, ⟨w, q, hs, hz1⟩, hz2⟩
    · rintro ⟨z, ⟨w, q, hs, hz1⟩, hz2⟩
      exact ⟨w, q, hs, ih.2 ⟨z, hz1, hz2⟩⟩

public theorem validPath_unique {u v₁ v₂ : V} {π : List ℕ}
    (h₁ : G.ValidPath u π v₁) (h₂ : G.ValidPath u π v₂) : v₁ = v₂ := by
  unfold ValidPath at h₁ h₂
  have : some v₁ = some v₂ := h₁.symm.trans h₂
  exact Option.some.inj this

/-- Every port number appearing in a valid path is a positive integer (`≥ 1`). -/
public theorem validPath_pos {u v : V} {π : List ℕ} (h : G.ValidPath u π v) :
    ∀ p ∈ π, 1 ≤ p := by
  induction π generalizing u with
  | nil => intro p hp; simp at hp
  | cons p ps ih =>
    rcases (G.validPath_cons_iff.1 h) with ⟨w, q, hs, hps⟩
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hmem
    · exact (G.step_eq_some_bounds hs).1.1
    · exact ih hps r hmem

/-- Reverse of a path `π` starting at `u`, collecting entry ports in reverse order (`rev(π)`). -/
public def revPath : V → List ℕ → Option (List ℕ)
  | _, [] => some []
  | u, p :: ps =>
    match G.step u p with
    | none => none
    | some (w, q) => (revPath w ps).map (· ++ [q])

@[simp]
public theorem revPath_nil (u : V) : G.revPath u [] = some [] := by rfl

@[simp]
public theorem revPath_cons (u : V) (p : ℕ) (ps : List ℕ) :
    G.revPath u (p :: ps) =
      match G.step u p with
      | none => none
      | some (w, q) => (G.revPath w ps).map (· ++ [q]) := by rfl

private theorem revPath_append_single {v w u : V} {rev ps : List ℕ} {p q : ℕ}
    (hval : G.ValidPath v rev w) (hrev : G.revPath v rev = some ps)
    (hs : G.step u p = some (w, q)) :
    G.revPath v (rev ++ [q]) = some (p :: ps) := by
  induction rev generalizing v ps with
  | nil =>
    have hvw : v = w := (G.validPath_nil_iff v w).1 hval
    subst hvw
    simp only [revPath_nil, Option.some.injEq] at hrev
    subst hrev
    simp [G.step_symm u p v q hs]
  | cons r rs ih =>
    rcases (G.validPath_cons_iff.1 hval) with ⟨z, s, hsr, hzs⟩
    simp only [revPath_cons, hsr] at hrev
    cases hzrev : G.revPath z rs with
    | none => simp [hzrev] at hrev
    | some ps' =>
      simp only [hzrev, Option.map_some, Option.some.injEq] at hrev
      subst hrev
      have hrec := ih hzs hzrev
      simp [List.cons_append, revPath_cons, hsr, hrec]

/-- Every valid path `π` from `u` to `v` has a reverse path `rev` of the same length leading from
`v` back to `u`, whose own reverse is `π`. -/
public theorem validPath_revPath {u v : V} {π : List ℕ} (h : G.ValidPath u π v) :
    ∃ rev, G.revPath u π = some rev ∧ rev.length = π.length ∧
      G.ValidPath v rev u ∧ G.revPath v rev = some π := by
  induction π generalizing u with
  | nil =>
    have hvu : u = v := (G.validPath_nil_iff u v).1 h
    subst hvu
    exact ⟨[], by simp, rfl, (G.validPath_nil_iff u u).2 rfl, by simp⟩
  | cons p ps ih =>
    rcases (G.validPath_cons_iff.1 h) with ⟨w, q, hs, hps⟩
    rcases ih hps with ⟨rev, hrev, hlen, hval, hrevrev⟩
    refine ⟨rev ++ [q], ?_, ?_, ?_, G.revPath_append_single hval hrevrev hs⟩
    · simp [hs, hrev]
    · simp [hlen]
    · refine G.validPath_append_iff.2 ⟨w, hval, ?_⟩
      exact G.validPath_cons_iff.2 ⟨u, p, G.step_symm u p w q hs, (G.validPath_nil_iff u u).2 rfl⟩

/-- A port-labeled graph is connected if every ordered pair of nodes is joined by a finite valid
path. -/
public def Connected : Prop :=
  ∀ u v : V, ∃ π : List ℕ, G.ValidPath u π v

public theorem connected_iff : G.Connected ↔ ∀ u v : V, ∃ π : List ℕ, G.ValidPath u π v :=
  Iff.rfl

public theorem Connected.exists_path (hconn : G.Connected) (u v : V) :
    ∃ π : List ℕ, G.ValidPath u π v :=
  hconn u v

public theorem Connected.symm_path {u v : V} {π : List ℕ} (h : G.ValidPath u π v) :
    ∃ π', G.ValidPath v π' u :=
  let ⟨rev, _, _, hval, _⟩ := G.validPath_revPath h
  ⟨rev, hval⟩

end PortGraph

/-! ### Path type, pair value, character, and weight -/

/-- Maximum port number appearing in a port sequence (`0` for the empty path). -/
public def maxPort (π : List ℕ) : ℕ :=
  π.foldl max 0

@[simp]
public theorem maxPort_nil : maxPort [] = 0 := by rfl

private theorem foldl_max_eq (a : ℕ) (l : List ℕ) :
    l.foldl max a = max a (l.foldl max 0) := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (max a x), ih (max 0 x), Nat.zero_max, Nat.max_assoc]

@[simp]
public theorem maxPort_cons (p : ℕ) (ps : List ℕ) :
    maxPort (p :: ps) = max p (maxPort ps) := by
  unfold maxPort
  simp only [List.foldl_cons, Nat.zero_max]
  exact foldl_max_eq p ps

public theorem le_maxPort_of_mem {p : ℕ} {π : List ℕ} (hp : p ∈ π) : p ≤ maxPort π := by
  induction π with
  | nil => simp at hp
  | cons x xs ih =>
    rw [maxPort_cons]
    rcases List.mem_cons.1 hp with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

public theorem maxPort_le_iff {m : ℕ} {π : List ℕ} :
    maxPort π ≤ m ↔ ∀ p ∈ π, p ≤ m := by
  induction π with
  | nil => simp
  | cons x xs ih =>
    simp [maxPort_cons, ih]

public theorem exists_mem_eq_maxPort {π : List ℕ} (hne : π ≠ []) :
    ∃ p ∈ π, p = maxPort π := by
  induction π with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, by simp, by simp⟩
    | cons y ys =>
      rcases ih (by simp) with ⟨q, hqmem, hqeq⟩
      rw [maxPort_cons]
      by_cases h : x ≤ maxPort (y :: ys)
      · refine ⟨q, List.mem_cons_of_mem x hqmem, ?_⟩
        rw [max_eq_right h, hqeq]
      · refine ⟨x, List.mem_cons_self, ?_⟩
        rw [max_eq_left (le_of_not_ge h)]

public theorem one_le_maxPort_of_pos {π : List ℕ} (hne : π ≠ []) (hpos : ∀ p ∈ π, 1 ≤ p) :
    1 ≤ maxPort π := by
  rcases exists_mem_eq_maxPort hne with ⟨p, hpmem, hpmax⟩
  rw [← hpmax]
  exact hpos p hpmem

/-- Type `τ(π) = (max(p₁, ..., p_δ), δ)` of a port sequence `π`. -/
public def pathType (π : List ℕ) : ℕ × ℕ :=
  (maxPort π, π.length)

@[simp]
public theorem pathType_fst (π : List ℕ) : (pathType π).1 = maxPort π := by rfl

@[simp]
public theorem pathType_snd (π : List ℕ) : (pathType π).2 = π.length := by rfl

public theorem pathType_eq (π : List ℕ) : pathType π = (maxPort π, π.length) := by rfl

/-- Value `val(x, y) = y · 2^y · x^y` of a pair of natural numbers (Section 1.3). -/
public def pairVal (xy : ℕ × ℕ) : ℕ :=
  xy.2 * 2 ^ xy.2 * xy.1 ^ xy.2

@[simp]
public theorem pairVal_mk (x y : ℕ) : pairVal (x, y) = y * 2 ^ y * x ^ y := by rfl

public theorem pairVal_pathType (π : List ℕ) :
    pairVal (pathType π) = π.length * 2 ^ π.length * maxPort π ^ π.length := by rfl

public theorem pairVal_zero_snd (x : ℕ) : pairVal (x, 0) = 0 := by
  simp [pairVal]

public theorem two_le_pairVal {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 2 ≤ pairVal (x, y) := by
  rw [pairVal_mk]
  have h2 : 2 ≤ 2 ^ y := by
    calc 2 = 2 ^ 1 := by omega
      _ ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) hy
  have hxpow : 1 ≤ x ^ y := Nat.one_le_pow y x hx
  have hmul : 1 * 2 * 1 ≤ y * 2 ^ y * x ^ y :=
    Nat.mul_le_mul (Nat.mul_le_mul hy h2) hxpow
  omega

public theorem pairVal_strictMono_fst {y : ℕ} (hy : 1 ≤ y) {x₁ x₂ : ℕ} (h : x₁ < x₂) :
    pairVal (x₁, y) < pairVal (x₂, y) := by
  rw [pairVal_mk, pairVal_mk]
  have hpos : 0 < y * 2 ^ y := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by omega)) hpos

public theorem pairVal_strictMono_snd {x : ℕ} (hx : 1 ≤ x) {y₁ y₂ : ℕ} (h : y₁ < y₂) :
    pairVal (x, y₁) < pairVal (x, y₂) := by
  rw [pairVal_mk, pairVal_mk]
  have h2 : 2 ^ y₁ ≤ 2 ^ y₂ := Nat.pow_le_pow_right (by omega) (le_of_lt h)
  have hxpow : x ^ y₁ ≤ x ^ y₂ := Nat.pow_le_pow_right hx (le_of_lt h)
  have h2pos : 0 < 2 ^ y₁ := Nat.pow_pos (by omega)
  have hxpos : 0 < x ^ y₁ := Nat.pow_pos (by omega)
  have h1 : y₁ * 2 ^ y₁ < y₂ * 2 ^ y₂ := by
    calc y₁ * 2 ^ y₁ < y₂ * 2 ^ y₁ := Nat.mul_lt_mul_of_pos_right h h2pos
      _ ≤ y₂ * 2 ^ y₂ := Nat.mul_le_mul_left y₂ h2
  calc y₁ * 2 ^ y₁ * x ^ y₁ < y₂ * 2 ^ y₂ * x ^ y₁ := Nat.mul_lt_mul_of_pos_right h1 hxpos
    _ ≤ y₂ * 2 ^ y₂ * x ^ y₂ := Nat.mul_le_mul_left _ hxpow

public theorem pairVal_mono_fst {y x₁ x₂ : ℕ} (h : x₁ ≤ x₂) :
    pairVal (x₁, y) ≤ pairVal (x₂, y) := by
  rw [pairVal_mk, pairVal_mk]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h y)

public theorem pairVal_mono_snd {x y₁ y₂ : ℕ} (hx : 1 ≤ x) (h : y₁ ≤ y₂) :
    pairVal (x, y₁) ≤ pairVal (x, y₂) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (pairVal_strictMono_snd hx hlt)

namespace PortGraph

variable {V : Type u} (G : PortGraph V)

/-- Weight `w(u, v)`: the smallest value `pairVal (pathType π)` over all valid paths `π`
from `u` to `v` in `G` (defaults to `0` if no path exists). -/
public noncomputable def weight (u v : V) : ℕ :=
  sInf { n : ℕ | ∃ π : List ℕ, G.ValidPath u π v ∧ pairVal (pathType π) = n }

/-- Character `c(u, v)`: the lexicographically smallest type `(m, δ)` among all valid paths
from `u` to `v` whose value equals `w(u, v)`. -/
public noncomputable def character (u v : V) : ℕ × ℕ :=
  let m := sInf { x : ℕ | ∃ π : List ℕ,
    G.ValidPath u π v ∧ pairVal (pathType π) = G.weight u v ∧ maxPort π = x }
  let δ := sInf { y : ℕ | ∃ π : List ℕ,
    G.ValidPath u π v ∧ pairVal (pathType π) = G.weight u v ∧ pathType π = (m, y) }
  (m, δ)

/-- Symmetric weight `W(u, v) = max(w(u, v), w(v, u))` (Section 1.4 and Section 3). -/
public noncomputable def symWeight (u v : V) : ℕ :=
  max (G.weight u v) (G.weight v u)

public theorem symWeight_eq (u v : V) : G.symWeight u v = max (G.weight u v) (G.weight v u) := by
  rfl

public theorem symWeight_comm (u v : V) : G.symWeight u v = G.symWeight v u :=
  max_comm _ _

public theorem weight_le_pairVal {u v : V} {π : List ℕ} (h : G.ValidPath u π v) :
    G.weight u v ≤ pairVal (pathType π) :=
  Nat.sInf_le ⟨π, h, rfl⟩

public theorem exists_validPath_weight {u v : V} (hconn : ∃ π, G.ValidPath u π v) :
    ∃ π : List ℕ, G.ValidPath u π v ∧ pairVal (pathType π) = G.weight u v := by
  rcases hconn with ⟨π₀, hπ₀⟩
  have hne : { n : ℕ | ∃ π : List ℕ, G.ValidPath u π v ∧ pairVal (pathType π) = n }.Nonempty :=
    ⟨pairVal (pathType π₀), π₀, hπ₀, rfl⟩
  exact Nat.sInf_mem hne

public theorem exists_validPath_character {u v : V} (hconn : ∃ π, G.ValidPath u π v) :
    ∃ π : List ℕ, G.ValidPath u π v ∧ pathType π = G.character u v ∧
      pairVal (pathType π) = G.weight u v := by
  rcases G.exists_validPath_weight hconn with ⟨π₀, hπ₀, hval₀⟩
  let S₁ : Set ℕ := { x : ℕ | ∃ π : List ℕ,
    G.ValidPath u π v ∧ pairVal (pathType π) = G.weight u v ∧ maxPort π = x }
  have hne₁ : S₁.Nonempty := ⟨maxPort π₀, π₀, hπ₀, hval₀, rfl⟩
  rcases Nat.sInf_mem hne₁ with ⟨π₁, hπ₁, hval₁, hm₁⟩
  let S₂ : Set ℕ := { y : ℕ | ∃ π : List ℕ,
    G.ValidPath u π v ∧ pairVal (pathType π) = G.weight u v ∧ pathType π = (sInf S₁, y) }
  have hne₂ : S₂.Nonempty := ⟨π₁.length, π₁, hπ₁, hval₁, Prod.ext hm₁ rfl⟩
  rcases Nat.sInf_mem hne₂ with ⟨π₂, hπ₂, hval₂, hty₂⟩
  exact ⟨π₂, hπ₂, hty₂, hval₂⟩

public theorem pairVal_character {u v : V} (hconn : ∃ π, G.ValidPath u π v) :
    pairVal (G.character u v) = G.weight u v := by
  rcases G.exists_validPath_character hconn with ⟨π, _, hty, hval⟩
  rw [← hty, hval]

public theorem character_lex_le {u v : V} {π : List ℕ}
    (h : G.ValidPath u π v) (hval : pairVal (pathType π) = G.weight u v) :
    (G.character u v).1 < (pathType π).1 ∨
      ((G.character u v).1 = (pathType π).1 ∧ (G.character u v).2 ≤ (pathType π).2) := by
  have hm_le : (G.character u v).1 ≤ maxPort π :=
    Nat.sInf_le ⟨π, h, hval, rfl⟩
  rcases lt_or_eq_of_le hm_le with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    exact Nat.sInf_le ⟨π, h, hval, Prod.ext heq.symm rfl⟩

@[simp]
public theorem weight_self (u : V) : G.weight u u = 0 := by
  have hle : G.weight u u ≤ 0 := G.weight_le_pairVal ((G.validPath_nil_iff u u).2 rfl)
  omega

@[simp]
public theorem symWeight_self (u : V) : G.symWeight u u = 0 := by
  simp [symWeight]

public theorem two_le_weight_of_ne {u v : V} (hne : u ≠ v) (hconn : ∃ π, G.ValidPath u π v) :
    2 ≤ G.weight u v := by
  rcases G.exists_validPath_weight hconn with ⟨π, hπ, hval⟩
  have hπne : π ≠ [] := by
    intro hnil
    subst hnil
    exact hne ((G.validPath_nil_iff u v).1 hπ)
  have hm : 1 ≤ maxPort π := one_le_maxPort_of_pos hπne (G.validPath_pos hπ)
  have hd : 1 ≤ π.length := List.length_pos_of_ne_nil hπne
  rw [← hval]
  exact two_le_pairVal hm hd

end PortGraph

/-- Worked numerical example from Section 1.3 (`main.tex:243-245`): for the four paths
`(2, 1, 2, 1)`, `(3, 10)`, `(4, 3)`, and `(64)`, their types are `(2, 4)`, `(10, 2)`, `(4, 2)`,
and `(64, 1)` with values `1024`, `800`, `128`, and `128`, so the lexicographically smallest
minimum-value type is `(4, 2)` of value `128`. -/
public theorem terminology_example :
    pathType [2, 1, 2, 1] = (2, 4) ∧ pairVal (pathType [2, 1, 2, 1]) = 1024 ∧
    pathType [3, 10] = (10, 2) ∧ pairVal (pathType [3, 10]) = 800 ∧
    pathType [4, 3] = (4, 2) ∧ pairVal (pathType [4, 3]) = 128 ∧
    pathType [64] = (64, 1) ∧ pairVal (pathType [64]) = 128 := by
  unfold pathType maxPort pairVal
  decide

/-! ### Deterministic mobile agent models -/

/-- A deterministic mobile-agent treasure hunt algorithm with internal state type `S`.
The agent has no a priori knowledge of the graph or treasure location, observes only the degree
of the current node and entry port numbers, and has unbounded memory. -/
public structure TreasureHuntAlg (S : Type u) where
  /-- Initial internal state given the degree of the starting (base) vertex. -/
  init : ℕ∞ → S
  /-- At each step, given the internal state and current vertex degree, optionally choose a port
  to traverse (`none` represents an internal step with zero edge traversals) and update state. -/
  step : S → ℕ∞ → Option ℕ × S
  /-- Update internal state upon entering a vertex through entry port `q` with degree `d`. -/
  recv : S → ℕ → ℕ∞ → S

namespace TreasureHuntAlg

variable {S : Type u} {V : Type v} (A : TreasureHuntAlg S) (G : PortGraph V)

/-- Full execution trace `(current vertex, internal state, edge traversals so far)` starting at
base vertex `b`. -/
public def runState (b : V) : ℕ → V × S × ℕ
  | 0 => (b, A.init (G.deg b), 0)
  | k + 1 =>
    let cur := runState b k
    let v := cur.1
    let s := cur.2.1
    let e := cur.2.2
    let res := A.step s (G.deg v)
    match res.1 with
    | none => (v, res.2, e)
    | some p =>
      match G.step v p with
      | none => (v, res.2, e)
      | some (w, q) => (w, A.recv res.2 q (G.deg w), e + 1)

@[simp]
public theorem runState_zero (b : V) :
    A.runState G b 0 = (b, A.init (G.deg b), 0) := by rfl

public theorem runState_succ (b : V) (k : ℕ) :
    A.runState G b (k + 1) =
      let cur := A.runState G b k
      let res := A.step cur.2.1 (G.deg cur.1)
      match res.1 with
      | none => (cur.1, res.2, cur.2.2)
      | some p =>
        match G.step cur.1 p with
        | none => (cur.1, res.2, cur.2.2)
        | some (w, q) => (w, A.recv res.2 q (G.deg w), cur.2.2 + 1) := by rfl

/-- Vertex occupied by agent `A` after `k` steps starting from base `b`. -/
public def pos (b : V) (k : ℕ) : V :=
  (A.runState G b k).1

public theorem pos_eq (b : V) (k : ℕ) : A.pos G b k = (A.runState G b k).1 := by rfl

/-- Number of edge traversals performed by agent `A` during its first `k` steps starting from
base `b`. -/
public def edgeCount (b : V) (k : ℕ) : ℕ :=
  (A.runState G b k).2.2

public theorem edgeCount_eq (b : V) (k : ℕ) : A.edgeCount G b k = (A.runState G b k).2.2 := by rfl

@[simp]
public theorem pos_zero (b : V) : A.pos G b 0 = b := by rfl

@[simp]
public theorem edgeCount_zero (b : V) : A.edgeCount G b 0 = 0 := by rfl

public theorem edgeCount_step_le (b : V) (k : ℕ) :
    A.edgeCount G b k ≤ A.edgeCount G b (k + 1) ∧
      A.edgeCount G b (k + 1) ≤ A.edgeCount G b k + 1 := by
  unfold edgeCount
  rw [runState_succ]
  dsimp only
  cases hact : (A.step (A.runState G b k).2.1 (G.deg (A.runState G b k).1)).1 with
  | none => simp
  | some p =>
    cases hst : G.step (A.runState G b k).1 p with
    | none => simp [hst]
    | some wq => simp [hst]

public theorem edgeCount_mono (b : V) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    A.edgeCount G b k₁ ≤ A.edgeCount G b k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (A.edgeCount_step_le G b _).1

/-- Whenever the agent moves to a different vertex at step `k + 1`, it traverses a valid edge
and its edge traversal count increases by `1`. -/
public theorem step_of_pos_ne (b : V) (k : ℕ) (hne : A.pos G b (k + 1) ≠ A.pos G b k) :
    (∃ p q, G.step (A.pos G b k) p = some (A.pos G b (k + 1), q)) ∧
      A.edgeCount G b (k + 1) = A.edgeCount G b k + 1 := by
  unfold pos edgeCount at *
  rw [runState_succ] at *
  dsimp only at *
  cases hact : (A.step (A.runState G b k).2.1 (G.deg (A.runState G b k).1)).1 with
  | none =>
    simp [hact] at hne
  | some p =>
    cases hst : G.step (A.runState G b k).1 p with
    | none =>
      simp [hact, hst] at hne
    | some wq =>
      exact ⟨⟨p, wq.2, by simp only [hst]⟩, by simp [hst]⟩

/-- `IsUniversalTreasureHunt.{w, u} A` asserts that `A` visits every target `t` from every base
`b` in every connected port-labeled graph on any vertex type in universe `w`. -/
public def IsUniversalTreasureHunt.{w} (A : TreasureHuntAlg S) : Prop :=
  ∀ (V : Type w) (G : PortGraph V), G.Connected → ∀ b t : V, ∃ k, A.pos G b k = t

public theorem isUniversalTreasureHunt_iff.{w} (A : TreasureHuntAlg S) :
    A.IsUniversalTreasureHunt.{u, w} ↔
      ∀ (V : Type w) (G : PortGraph V), G.Connected → ∀ b t : V, ∃ k, A.pos G b k = t :=
  Iff.rfl

end TreasureHuntAlg

/-- A deterministic synchronous mobile-agent rendezvous algorithm with internal state type `S`,
parameterized by the agent's positive integer label `ℓ`. -/
public structure RendezvousAlg (S : Type u) where
  /-- Initial internal state given the agent's label `ℓ` and starting vertex degree `d`. -/
  init : ℕ → ℕ∞ → S
  /-- In each synchronous round after wakeup, given current state and current vertex degree,
  either stay idle (`none`) or choose a port `some p` to traverse, returning the next state. -/
  round : S → ℕ∞ → Option ℕ × S
  /-- Update internal state upon entering a vertex through entry port `q` with degree `d`. -/
  recv : S → ℕ → ℕ∞ → S

namespace RendezvousAlg

variable {S : Type u} {V : Type v} (A : RendezvousAlg S) (G : PortGraph V)

/-- Execution `(current vertex, internal state)` of an agent with label `ℓ` starting at `v₀`,
indexed by the number of synchronous rounds elapsed since its wakeup. -/
public def runFromWakeup (v₀ : V) (ℓ : ℕ) : ℕ → V × S
  | 0 => (v₀, A.init ℓ (G.deg v₀))
  | r + 1 =>
    let cur := runFromWakeup v₀ ℓ r
    let res := A.round cur.2 (G.deg cur.1)
    match res.1 with
    | none => (cur.1, res.2)
    | some p =>
      match G.step cur.1 p with
      | none => (cur.1, res.2)
      | some (w, q) => (w, A.recv res.2 q (G.deg w))

@[simp]
public theorem runFromWakeup_zero (v₀ : V) (ℓ : ℕ) :
    A.runFromWakeup G v₀ ℓ 0 = (v₀, A.init ℓ (G.deg v₀)) := by rfl

public theorem runFromWakeup_succ (v₀ : V) (ℓ r : ℕ) :
    A.runFromWakeup G v₀ ℓ (r + 1) =
      let cur := A.runFromWakeup G v₀ ℓ r
      let res := A.round cur.2 (G.deg cur.1)
      match res.1 with
      | none => (cur.1, res.2)
      | some p =>
        match G.step cur.1 p with
        | none => (cur.1, res.2)
        | some (w, q) => (w, A.recv res.2 q (G.deg w)) := by rfl

/-- Vertex occupied at global round `t` by an agent starting at `v₀` with label `ℓ` woken up
at round `τ` (idle at `v₀` for all `t ≤ τ`). -/
public def agentPos (v₀ : V) (ℓ τ t : ℕ) : V :=
  (A.runFromWakeup G v₀ ℓ (t - τ)).1

public theorem agentPos_eq (v₀ : V) (ℓ τ t : ℕ) :
    A.agentPos G v₀ ℓ τ t = (A.runFromWakeup G v₀ ℓ (t - τ)).1 := by rfl

public theorem agentPos_of_le (v₀ : V) (ℓ τ t : ℕ) (h : t ≤ τ) :
    A.agentPos G v₀ ℓ τ t = v₀ := by
  unfold agentPos
  have hsub : t - τ = 0 := Nat.sub_eq_zero_of_le h
  rw [hsub, runFromWakeup_zero]

public theorem agentPos_add (v₀ : V) (ℓ τ r : ℕ) :
    A.agentPos G v₀ ℓ τ (τ + r) = (A.runFromWakeup G v₀ ℓ r).1 := by
  unfold agentPos
  simp

/-- Two agents meet (achieve rendezvous) at global round `t` if they occupy the same vertex at
round `t` (crossing the same edge in opposite directions is not a meeting). -/
public def MeetAt (v₁ : V) (ℓ₁ τ₁ : ℕ) (v₂ : V) (ℓ₂ τ₂ : ℕ) (t : ℕ) : Prop :=
  A.agentPos G v₁ ℓ₁ τ₁ t = A.agentPos G v₂ ℓ₂ τ₂ t

public theorem meetAt_iff (v₁ : V) (ℓ₁ τ₁ : ℕ) (v₂ : V) (ℓ₂ τ₂ : ℕ) (t : ℕ) :
    A.MeetAt G v₁ ℓ₁ τ₁ v₂ ℓ₂ τ₂ t ↔
      A.agentPos G v₁ ℓ₁ τ₁ t = A.agentPos G v₂ ℓ₂ τ₂ t :=
  Iff.rfl

public theorem le_of_meetAt_ne {v₁ v₂ : V} (hne : v₁ ≠ v₂) {ℓ₁ τ₁ ℓ₂ τ₂ t : ℕ}
    (hmeet : A.MeetAt G v₁ ℓ₁ τ₁ v₂ ℓ₂ τ₂ t) : min τ₁ τ₂ ≤ t := by
  by_contra hlt
  push Not at hlt
  have h1 : t ≤ τ₁ := le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _))
  have h2 : t ≤ τ₂ := le_of_lt (lt_of_lt_of_le hlt (min_le_right _ _))
  unfold MeetAt at hmeet
  rw [A.agentPos_of_le G v₁ ℓ₁ τ₁ t h1, A.agentPos_of_le G v₂ ℓ₂ τ₂ t h2] at hmeet
  exact hne hmeet

/-- `IsUniversalRendezvous.{w, u} A` asserts that `A` accomplishes rendezvous for every instance
with distinct positive labels and arbitrary wakeup rounds on every connected graph in universe
`w`. -/
public def IsUniversalRendezvous.{w} (A : RendezvousAlg S) : Prop :=
  ∀ (V : Type w) (G : PortGraph V), G.Connected →
    ∀ (v₁ v₂ : V) (ℓ₁ ℓ₂ τ₁ τ₂ : ℕ), 1 ≤ ℓ₁ → 1 ≤ ℓ₂ → ℓ₁ ≠ ℓ₂ →
      ∃ t, min τ₁ τ₂ ≤ t ∧ A.MeetAt G v₁ ℓ₁ τ₁ v₂ ℓ₂ τ₂ t

public theorem isUniversalRendezvous_iff.{w} (A : RendezvousAlg S) :
    A.IsUniversalRendezvous.{u, w} ↔
      ∀ (V : Type w) (G : PortGraph V), G.Connected →
        ∀ (v₁ v₂ : V) (ℓ₁ ℓ₂ τ₁ τ₂ : ℕ), 1 ≤ ℓ₁ → 1 ≤ ℓ₂ → ℓ₁ ≠ ℓ₂ →
          ∃ t, min τ₁ τ₂ ≤ t ∧ A.MeetAt G v₁ ℓ₁ τ₁ v₂ ℓ₂ τ₂ t :=
  Iff.rfl

end RendezvousAlg

end Papers.arxiv_2310_01136
