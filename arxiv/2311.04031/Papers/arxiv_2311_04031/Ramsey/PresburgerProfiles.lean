module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.WithBot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Presburger Profiles, Compatibility Matrices, and Arithmetic Progressions

This module formalizes the core structural lemmas of Section 4 (`sec:presburger`,
`main.tex:1081-1263`) for conjunctive Presburger systems with strict inequalities and modulo
constraints:

* **Lemma `lem:admissible-compatible`** (`main.tex:1118-1181`): an infinite directed clique exists
  iff there is an admissible profile `p ∈ ℤ_ω^{2n}` admitting a compatible sequence.
* **Lemma `presburger-compatibility-matrices`** (`main.tex:1205-1214`): existence of a compatible
  sequence is equivalent to existence of an injective sequence satisfying the modulo constraints,
  the matrix inequality `A_{p,c} a_k ≥ b_{p,c}`, and simultaneous unboundedness of `B_p`.
* **Lemma `lem:compatible`** (`main.tex:1222-1263`): existence of a compatible sequence is
  equivalent to existence of an arithmetic progression `a_0 + k • step` (`step ≠ 0`) satisfying
  `A_{p,c} a_0 ≥ b_{p,c}`, `A_{p,c} step ≥ 0`, `B_p step ≫ 0`, and the modulo conditions.

## Main definitions

* `Papers.arxiv_2311_04031.PresburgerSystem`: conjunctive Presburger system
  `(presburger-variable-free)` (`main.tex:1082`).
* `Papers.arxiv_2311_04031.PresburgerProfile`: profile `p ∈ ℤ_ω^{2n}` using `WithTop ℤ`.
* `Papers.arxiv_2311_04031.PresburgerProfile.Admissible`: admissibility predicate.
* `Papers.arxiv_2311_04031.PresburgerSystem.CompatibleSeq`: profile compatibility.

## Main results

* `Papers.arxiv_2311_04031.presburger_clique_iff_admissible_compatible`:
  **Lemma `lem:admissible-compatible`**.
* `Papers.arxiv_2311_04031.presburger_compatible_iff_matrices`:
  **Lemma `presburger-compatibility-matrices`**.
* `Papers.arxiv_2311_04031.presburger_compatible_iff_arith_prog`:
  **Lemma `lem:compatible`**.
-/

public section

namespace Papers.arxiv_2311_04031

/-- Integer dot product of two `Fin l → ℤ` vectors. -/
@[expose] def intDot {l : ℕ} (a b : Fin l → ℤ) : ℤ :=
  ∑ i : Fin l, a i * b i

/-- Explicit sum representation of `intDot`. -/
theorem intDot_eq_sum {l : ℕ} (a b : Fin l → ℤ) :
    intDot a b = ∑ i : Fin l, a i * b i := rfl

theorem intDot_add {l : ℕ} (a b₁ b₂ : Fin l → ℤ) :
    intDot a (b₁ + b₂) = intDot a b₁ + intDot a b₂ := by
  simp only [intDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem intDot_sub {l : ℕ} (a b₁ b₂ : Fin l → ℤ) :
    intDot a (b₁ - b₂) = intDot a b₁ - intDot a b₂ := by
  simp only [intDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem intDot_smul {l : ℕ} (a : Fin l → ℤ) (c : ℤ) (b : Fin l → ℤ) :
    intDot a (fun i => c * b i) = c * intDot a b := by
  simp only [intDot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Conjunctive Presburger system (`main.tex:1082`):
`⋀_{i < n} r_i^T x < s_i^T y + t_i^T z + h_i ∧ ⋀_{j < k} u_j^T x ≈_{e_j} v_j^T y + w_j^T z + d_j`
with modulus `e_j = modPred j + 1 > 0`. -/
@[ext]
structure PresburgerSystem (d m n k : ℕ) where
  /-- Left-hand `x`-coefficients of the `n` strict inequalities. -/
  r : Fin n → (Fin d → ℤ)
  /-- Right-hand `y`-coefficients of the `n` strict inequalities. -/
  s : Fin n → (Fin d → ℤ)
  /-- Parameter `z`-coefficients of the `n` strict inequalities. -/
  t : Fin n → (Fin m → ℤ)
  /-- Constant offsets of the `n` strict inequalities. -/
  h : Fin n → ℤ
  /-- Left-hand `x`-coefficients of the `k` modulo constraints. -/
  u : Fin k → (Fin d → ℤ)
  /-- Right-hand `y`-coefficients of the `k` modulo constraints. -/
  v : Fin k → (Fin d → ℤ)
  /-- Parameter `z`-coefficients of the `k` modulo constraints. -/
  w : Fin k → (Fin m → ℤ)
  /-- Constant offsets of the `k` modulo constraints. -/
  dConst : Fin k → ℤ
  /-- Predecessor of each modulus (`e_j = modPred j + 1 ≥ 1`). -/
  modPred : Fin k → ℕ
  /-- Polarity of each modulo constraint (`true` for `≡`, `false` for `≢`). -/
  modEq : Fin k → Bool

namespace PresburgerSystem

variable {d m n k : ℕ}

/-- Left-hand side `f_i(x) = r_i^T x` of the `i`-th inequality (`main.tex:1126`). -/
@[expose] def f (sys : PresburgerSystem d m n k) (i : Fin n) (x : Fin d → ℤ) : ℤ :=
  intDot (sys.r i) x

/-- Explicit formula for `PresburgerSystem.f`. -/
theorem f_eq_intDot (sys : PresburgerSystem d m n k) (i : Fin n) (x : Fin d → ℤ) :
    sys.f i x = intDot (sys.r i) x := rfl

/-- Right-hand side `g_i(y) = s_i^T y + t_i^T c + h_i` of the `i`-th inequality
(`main.tex:1127`). -/
@[expose] def g (sys : PresburgerSystem d m n k) (c : Fin m → ℤ) (i : Fin n)
    (y : Fin d → ℤ) : ℤ :=
  intDot (sys.s i) y + intDot (sys.t i) c + sys.h i

/-- Explicit formula for `PresburgerSystem.g`. -/
theorem g_eq_intDot (sys : PresburgerSystem d m n k) (c : Fin m → ℤ) (i : Fin n)
    (y : Fin d → ℤ) :
    sys.g c i y = intDot (sys.s i) y + intDot (sys.t i) c + sys.h i := rfl

/-- Modulus `e_j = modPred j + 1` as an integer. -/
@[expose] def modVal (sys : PresburgerSystem d m n k) (j : Fin k) : ℤ :=
  ((sys.modPred j + 1 : ℕ) : ℤ)

/-- Satisfaction of the `j`-th modulo constraint at `(x, y, c)`. -/
@[expose] def ModHolds (sys : PresburgerSystem d m n k) (c : Fin m → ℤ) (j : Fin k)
    (x y : Fin d → ℤ) : Prop :=
  let diff := intDot (sys.u j) x - (intDot (sys.v j) y + intDot (sys.w j) c + sys.dConst j)
  if sys.modEq j then sys.modVal j ∣ diff else ¬(sys.modVal j ∣ diff)

/-- Full satisfaction of `sys` at `(x, y, c)`. -/
@[expose] def Holds (sys : PresburgerSystem d m n k) (c : Fin m → ℤ)
    (x y : Fin d → ℤ) : Prop :=
  (∀ i : Fin n, sys.f i x < sys.g c i y) ∧ (∀ j : Fin k, sys.ModHolds c j x y)

end PresburgerSystem

/-- A Presburger profile `p ∈ ℤ_ω^{2n}` (`main.tex:1109`), pairing `(p_{2i-1}, p_{2i})` in
`WithTop ℤ × WithTop ℤ` for each inequality index `i : Fin n`. -/
abbrev PresburgerProfile (n : ℕ) : Type := Fin n → (WithTop ℤ × WithTop ℤ)

/-- A profile `p` is *admissible* (`main.tex:1116-1117`) if for every `i`, `p_{2i-1} < p_{2i}` or
`p_{2i} = ω`. -/
@[expose] def PresburgerProfile.Admissible {n : ℕ} (p : PresburgerProfile n) : Prop :=
  ∀ i : Fin n, (p i).1 < (p i).2 ∨ (p i).2 = ⊤

namespace PresburgerSystem

variable {d m n k : ℕ}

/-- A sequence `a : ℕ → Fin d → ℤ` is *compatible with `p` for `c`* (`main.tex:1112-1114`) if
it is injective, satisfies all modulo constraints for `i < j`, and satisfies
`sup_l f_i(a_l) ≤ p_{2i-1}` and `p_{2i} ≤ liminf_l g_i(a_l)` for all `i : Fin n`. -/
@[expose] def CompatibleSeq (sys : PresburgerSystem d m n k) (p : PresburgerProfile n)
    (c : Fin m → ℤ) (a : ℕ → Fin d → ℤ) : Prop :=
  Function.Injective a ∧
  (∀ ⦃l₁ l₂ : ℕ⦄, l₁ < l₂ → ∀ j : Fin k, sys.ModHolds c j (a l₁) (a l₂)) ∧
  (∀ i : Fin n,
    (∀ l : ℕ, ((sys.f i (a l) : ℤ) : WithTop ℤ) ≤ (p i).1) ∧
    match (p i).2 with
    | ⊤ => ∀ M : ℤ, ∃ N : ℕ, ∀ l ≥ N, M ≤ sys.g c i (a l)
    | (b : ℤ) => ∃ N : ℕ, ∀ l ≥ N, b ≤ sys.g c i (a l))

/-- Strictly increasing subsequences preserve compatibility with a profile `p`. -/
theorem CompatibleSeq.comp_strictMono {sys : PresburgerSystem d m n k} {p : PresburgerProfile n}
    {c : Fin m → ℤ} {a : ℕ → Fin d → ℤ} (ha : sys.CompatibleSeq p c a)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : sys.CompatibleSeq p c (a ∘ φ) := by
  refine ⟨ha.1.comp hφ.injective, fun l₁ l₂ hl j => ha.2.1 (hφ hl) j, fun i => ?_⟩
  obtain ⟨hf, hg⟩ := ha.2.2 i
  refine ⟨fun l => hf (φ l), ?_⟩
  cases hp2 : (p i).2 with
  | top =>
    rw [hp2] at hg
    intro M
    obtain ⟨N, hN⟩ := hg M
    exact ⟨N, fun l hl => hN (φ l) (le_trans hl (hφ.id_le l))⟩
  | coe b =>
    rw [hp2] at hg
    obtain ⟨N, hN⟩ := hg
    exact ⟨N, fun l hl => hN (φ l) (le_trans hl (hφ.id_le l))⟩

/-- Matrix inequality condition `A_{p,c} x ≥ b_{p,c}` (`main.tex:1191-1196`). -/
@[expose] def MatrixAOK (sys : PresburgerSystem d m n k) (p : PresburgerProfile n)
    (c : Fin m → ℤ) (x : Fin d → ℤ) : Prop :=
  ∀ i : Fin n,
    (match (p i).1 with | ⊤ => True | (u : ℤ) => sys.f i x ≤ u) ∧
    (match (p i).2 with | ⊤ => True | (b : ℤ) => b ≤ sys.g c i x)

/-- Homogeneous cone condition `A_{p,c} step ≥ 0` (`main.tex:1227`). -/
@[expose] def MatrixADirOK (sys : PresburgerSystem d m n k) (p : PresburgerProfile n)
    (step : Fin d → ℤ) : Prop :=
  ∀ i : Fin n,
    ((p i).1 ≠ ⊤ → sys.f i step ≤ 0) ∧
    ((p i).2 ≠ ⊤ → 0 ≤ intDot (sys.s i) step)

/-- Strict unboundedness direction condition `B_p step ≫ 0` (`main.tex:1227`). -/
@[expose] def MatrixBPos (sys : PresburgerSystem d m n k) (p : PresburgerProfile n)
    (step : Fin d → ℤ) : Prop :=
  ∀ i : Fin n, (p i).2 = ⊤ → 0 < intDot (sys.s i) step

/-- Simultaneous unboundedness of `B_p` on `a` (`main.tex:1201-1203`). -/
@[expose] def SimultaneouslyUnboundedB (sys : PresburgerSystem d m n k) (p : PresburgerProfile n)
    (a : ℕ → Fin d → ℤ) : Prop :=
  ∀ M : ℤ, ∃ N : ℕ, ∀ l ≥ N, ∀ i : Fin n, (p i).2 = ⊤ → M ≤ intDot (sys.s i) (a l)

end PresburgerSystem

private theorem exists_max_of_bddAbove_int (f : ℕ → ℤ) (h : ∃ M : ℤ, ∀ l : ℕ, f l ≤ M) :
    ∃ l₀ : ℕ, ∀ l : ℕ, f l ≤ f l₀ := by
  classical
  obtain ⟨M, hM⟩ := h
  have hne : ∃ d : ℕ, ∃ l : ℕ, M - f l = d := ⟨(M - f 0).toNat, 0, by have := hM 0; omega⟩
  let dMin := Nat.find hne
  obtain ⟨l₀, hl₀⟩ := Nat.find_spec hne
  refine ⟨l₀, fun l => ?_⟩
  have hle : dMin ≤ (M - f l).toNat :=
    Nat.find_min' hne ⟨l, by have := hM l; omega⟩
  have hMl := hM l
  omega

/-- **Lemma `lem:admissible-compatible`** (`main.tex:1118-1181`):
For a conjunctive Presburger system `sys` and parameter vector `c`, an infinite clique exists if
and only if there is an admissible profile `p ∈ ℤ_ω^{2n}` admitting a compatible sequence. -/
theorem presburger_clique_iff_admissible_compatible {d m n k : ℕ}
    (sys : PresburgerSystem d m n k) (c : Fin m → ℤ) :
    HasInfiniteClique (sys.Holds c) ↔
      ∃ p : PresburgerProfile n, p.Admissible ∧ ∃ a, sys.CompatibleSeq p c a := by
  classical
  constructor
  · rintro ⟨a, ha_inj, ha_edge⟩
    let p : PresburgerProfile n := fun i =>
      if h : ∃ M : ℤ, ∀ l : ℕ, sys.f i (a l) ≤ M then
        let l₀ := Classical.choose (exists_max_of_bddAbove_int (fun l => sys.f i (a l)) h)
        ((sys.f i (a l₀) : WithTop ℤ), ((sys.f i (a l₀) + 1 : ℤ) : WithTop ℤ))
      else (⊤, ⊤)
    refine ⟨p, ?_, a, ha_inj, fun l₁ l₂ hl j => (ha_edge hl).2 j, ?_⟩
    · intro i
      dsimp only [p]
      split_ifs with h
      · left
        exact WithTop.coe_lt_coe.mpr (by omega)
      · exact Or.inr rfl
    · intro i
      dsimp only [p]
      split_ifs with h
      · set l₀ := Classical.choose (exists_max_of_bddAbove_int (fun l => sys.f i (a l)) h)
        have hl₀ : ∀ l : ℕ, sys.f i (a l) ≤ sys.f i (a l₀) :=
          Classical.choose_spec (exists_max_of_bddAbove_int (fun l => sys.f i (a l)) h)
        refine ⟨fun l => WithTop.coe_le_coe.mpr (hl₀ l), ?_⟩
        refine ⟨l₀ + 1, fun l hl => ?_⟩
        have hlt := (ha_edge (by omega : l₀ < l)).1 i
        omega
      · push Not at h
        refine ⟨fun _ => le_top, fun M => ?_⟩
        obtain ⟨l₀, hl₀⟩ := h M
        refine ⟨l₀ + 1, fun l hl => ?_⟩
        have hlt := (ha_edge (by omega : l₀ < l)).1 i
        omega
  · rintro ⟨p, hadm, a₀, ha₀⟩
    -- Refine `a₀` coordinate-by-coordinate for `r = 0, ..., n`
    have hstep : ∀ r : ℕ, r ≤ n →
        ∃ a : ℕ → Fin d → ℤ, sys.CompatibleSeq p c a ∧
          ∀ i : Fin n, i.val < r → ∀ ⦃l₁ l₂ : ℕ⦄, l₁ < l₂ → sys.f i (a l₁) < sys.g c i (a l₂) := by
      intro r hr
      induction r with
      | zero => exact ⟨a₀, ha₀, fun _ hi => by omega⟩
      | succ r' ih =>
        obtain ⟨a, ha_comp, ha_prev⟩ := ih (by omega)
        let idx : Fin n := ⟨r', hr⟩
        obtain ⟨hf_idx, hg_idx⟩ := ha_comp.2.2 idx
        cases hp2 : (p idx).2 with
        | coe b =>
          rw [hp2] at hg_idx
          have hadm_i := hadm idx
          rw [hp2] at hadm_i
          have hlt_p : (p idx).1 < (b : WithTop ℤ) := by
            rcases hadm_i with h1 | h2
            · exact h1
            · simp at h2
          cases hp1 : (p idx).1 with
          | top => rw [hp1] at hlt_p; exact absurd hlt_p (not_lt_of_ge le_top)
          | coe u =>
            rw [hp1] at hlt_p hf_idx
            have hub : u < b := WithTop.coe_lt_coe.mp hlt_p
            obtain ⟨N, hN⟩ := hg_idx
            let φ : ℕ → ℕ := fun l => N + l
            have hφ : StrictMono φ := fun _ _ h => by dsimp only [φ]; omega
            refine ⟨a ∘ φ, ha_comp.comp_strictMono hφ, fun i hi l₁ l₂ hl => ?_⟩
            by_cases hlt : i.val < r'
            · exact ha_prev i hlt (hφ hl)
            · have heq : i = idx := Fin.ext (by dsimp only [idx]; omega)
              subst heq
              have h1 : sys.f idx (a (φ l₁)) ≤ u := WithTop.coe_le_coe.mp (hf_idx (φ l₁))
              have h2 : b ≤ sys.g c idx (a (φ l₂)) := hN (φ l₂) (by dsimp only [φ]; omega)
              dsimp only [Function.comp_apply]
              omega
        | top =>
          rw [hp2] at hg_idx
          -- Build strictly increasing sequence `(φ s, max_{t ≤ s} f_idx(a (φ t)))`
          let nextIdx : ℕ → ℤ → ℕ := fun prev M =>
            max (prev + 1) (Classical.choose (hg_idx M))
          let build : ℕ → ℕ × ℤ := fun s =>
            Nat.rec (0, sys.f idx (a 0))
              (fun _ prev =>
                let nxt := nextIdx prev.1 (prev.2 + 1)
                (nxt, max prev.2 (sys.f idx (a nxt)))) s
          let φ : ℕ → ℕ := fun s => (build s).1
          have hφ_step : ∀ s : ℕ, φ s < φ (s + 1) := fun s => by
            change (build s).1 < nextIdx (build s).1 ((build s).2 + 1)
            dsimp only [nextIdx]
            exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
          have hφ : StrictMono φ := strictMono_nat_of_lt_succ hφ_step
          have hmax_le : ∀ s t : ℕ, t ≤ s → sys.f idx (a (φ t)) ≤ (build s).2 := by
            intro s
            induction s with
            | zero =>
              intro t ht
              have : t = 0 := by omega
              subst this; exact le_refl _
            | succ s' ihs =>
              intro t ht
              change sys.f idx (a (φ t)) ≤ max (build s').2 (sys.f idx (a (φ (s' + 1))))
              by_cases hle : t ≤ s'
              · exact (ihs t hle).trans (le_max_left _ _)
              · have heq : t = s' + 1 := by omega
                subst heq
                exact le_max_right _ _
          have hg_gt : ∀ s : ℕ, (build s).2 < sys.g c idx (a (φ (s + 1))) := fun s => by
            have hspec := Classical.choose_spec (hg_idx ((build s).2 + 1))
            have hge : Classical.choose (hg_idx ((build s).2 + 1)) ≤ φ (s + 1) :=
              le_max_right _ _
            have h1 := hspec (φ (s + 1)) hge
            omega
          refine ⟨a ∘ φ, ha_comp.comp_strictMono hφ, fun i hi l₁ l₂ hl => ?_⟩
          by_cases hlt : i.val < r'
          · exact ha_prev i hlt (hφ hl)
          · have heq : i = idx := Fin.ext (by dsimp only [idx]; omega)
            subst heq
            cases l₂ with
            | zero => omega
            | succ l₂' =>
              have hle : l₁ ≤ l₂' := by omega
              exact lt_of_le_of_lt (hmax_le l₂' l₁ hle) (hg_gt l₂')
    obtain ⟨a, ha_comp, ha_ineq⟩ := hstep n (le_refl n)
    exact ⟨a, ha_comp.1, fun l₁ l₂ hl => ⟨fun i => ha_ineq i i.isLt hl, ha_comp.2.1 hl⟩⟩

/-- **Lemma `presburger-compatibility-matrices`** (`main.tex:1205-1214`):
There exists a sequence compatible with `p` for `c` if and only if there exists an injective
sequence satisfying the modulo constraints, `A_{p,c} a_l ≥ b_{p,c}` for all `l`, and simultaneous
unboundedness of `B_p`. -/
theorem presburger_compatible_iff_matrices {d m n k : ℕ}
    (sys : PresburgerSystem d m n k) (p : PresburgerProfile n) (c : Fin m → ℤ) :
    (∃ a, sys.CompatibleSeq p c a) ↔
      ∃ a : ℕ → Fin d → ℤ,
        Function.Injective a ∧
        (∀ ⦃l₁ l₂ : ℕ⦄, l₁ < l₂ → ∀ j : Fin k, sys.ModHolds c j (a l₁) (a l₂)) ∧
        (∀ l : ℕ, sys.MatrixAOK p c (a l)) ∧
        sys.SimultaneouslyUnboundedB p a := by
  classical
  constructor
  · rintro ⟨a, ha_inj, ha_mod, ha_prof⟩
    -- Shift past the threshold `N_i` for every finite `p_{2i}`
    let thresh : Fin n → ℕ := fun i =>
      match h : (p i).2 with
      | ⊤ => 0
      | (b : ℤ) => Classical.choose (by have := (ha_prof i).2; rwa [h] at this)
    let N₀ : ℕ := (List.finRange n).foldl (fun acc i => max acc (thresh i)) 0
    have hN₀ : ∀ i : Fin n, thresh i ≤ N₀ := by
      have hfold : ∀ (l : List (Fin n)) (init : ℕ),
          init ≤ l.foldl (fun acc i => max acc (thresh i)) init ∧
          ∀ i ∈ l, thresh i ≤ l.foldl (fun acc i => max acc (thresh i)) init := by
        intro l
        induction l with
        | nil => intro init; exact ⟨le_refl _, fun _ h => by simp at h⟩
        | cons x rest ih =>
          intro init
          simp only [List.foldl_cons, List.mem_cons]
          obtain ⟨h1, h2⟩ := ih (max init (thresh x))
          refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_⟩
          rcases hy with rfl | hy'
          · exact le_trans (le_max_right _ _) h1
          · exact h2 y hy'
      exact fun i => (hfold (List.finRange n) 0).2 i (List.mem_finRange i)
    let a' : ℕ → Fin d → ℤ := fun l => a (N₀ + l)
    refine ⟨a', fun l₁ l₂ h => by have := ha_inj h; omega,
      fun l₁ l₂ hl j => ha_mod (by omega : N₀ + l₁ < N₀ + l₂) j, ?_, ?_⟩
    · intro l i
      obtain ⟨hf, hg⟩ := ha_prof i
      constructor
      · cases hp1 : (p i).1 with
        | top => trivial
        | coe u =>
          have h1 := hf (N₀ + l)
          rw [hp1] at h1
          exact WithTop.coe_le_coe.mp h1
      · cases hp2 : (p i).2 with
        | top => trivial
        | coe b =>
          have hspec := Classical.choose_spec
            (show ∃ N : ℕ, ∀ r ≥ N, b ≤ sys.g c i (a r) by rwa [hp2] at hg)
          have hle : thresh i ≤ N₀ + l := (hN₀ i).trans (Nat.le_add_right _ _)
          have hth : thresh i = Classical.choose
              (show ∃ N : ℕ, ∀ r ≥ N, b ≤ sys.g c i (a r) by rwa [hp2] at hg) := by
            dsimp only [thresh]
            split
            · rename_i h'; rw [hp2] at h'; cases h'
            · rename_i b' h'; rw [hp2] at h'; cases h'; rfl
          rw [← hth] at hspec
          exact hspec (N₀ + l) hle
    · intro M
      -- For each `i` with `(p i).2 = ⊤`, get threshold where `M + |t_i^T c + h_i| ≤ g_i(a l)`
      let threshM : Fin n → ℕ := fun i =>
        if h : (p i).2 = ⊤ then
          Classical.choose ((show ∀ M' : ℤ, ∃ N : ℕ, ∀ r ≥ N, M' ≤ sys.g c i (a r) by
            have := (ha_prof i).2; rwa [h] at this) (M + intDot (sys.t i) c + sys.h i))
        else 0
      let NM : ℕ := (List.finRange n).foldl (fun acc i => max acc (threshM i)) 0
      have hNM : ∀ i : Fin n, threshM i ≤ NM := by
        have hfold : ∀ (l : List (Fin n)) (init : ℕ),
            init ≤ l.foldl (fun acc i => max acc (threshM i)) init ∧
            ∀ i ∈ l, threshM i ≤ l.foldl (fun acc i => max acc (threshM i)) init := by
          intro l
          induction l with
          | nil => intro init; exact ⟨le_refl _, fun _ h => by simp at h⟩
          | cons x rest ih =>
            intro init
            simp only [List.foldl_cons, List.mem_cons]
            obtain ⟨h1, h2⟩ := ih (max init (threshM x))
            refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_⟩
            rcases hy with rfl | hy'
            · exact le_trans (le_max_right _ _) h1
            · exact h2 y hy'
        exact fun i => (hfold (List.finRange n) 0).2 i (List.mem_finRange i)
      refine ⟨NM, fun l hl i hi => ?_⟩
      have hspec := Classical.choose_spec
        ((show ∀ M' : ℤ, ∃ N : ℕ, ∀ r ≥ N, M' ≤ sys.g c i (a r) by
          have := (ha_prof i).2; rwa [hi] at this) (M + intDot (sys.t i) c + sys.h i))
      have hle : threshM i ≤ N₀ + l := le_trans (hNM i) (le_trans hl (Nat.le_add_left _ _))
      have hth : threshM i = Classical.choose
          ((show ∀ M' : ℤ, ∃ N : ℕ, ∀ r ≥ N, M' ≤ sys.g c i (a r) by
            have := (ha_prof i).2; rwa [hi] at this) (M + intDot (sys.t i) c + sys.h i)) := by
        simp [threshM, hi]
      rw [← hth] at hspec
      have hg := hspec (N₀ + l) hle
      dsimp only [PresburgerSystem.g] at hg
      linarith
  · rintro ⟨a, ha_inj, ha_mod, ha_A, ha_B⟩
    refine ⟨a, ha_inj, ha_mod, fun i => ⟨fun l => ?_, ?_⟩⟩
    · have h1 := (ha_A l i).1
      cases hp1 : (p i).1 with
      | top => exact le_top
      | coe u =>
        rw [hp1] at h1
        exact WithTop.coe_le_coe.mpr h1
    · cases hp2 : (p i).2 with
      | top =>
        intro M
        obtain ⟨N, hN⟩ := ha_B (M - intDot (sys.t i) c - sys.h i)
        refine ⟨N, fun l hl => ?_⟩
        have h1 := hN l hl i hp2
        dsimp only [PresburgerSystem.g]
        linarith
      | coe b =>
        refine ⟨0, fun l _ => ?_⟩
        have h2 := (ha_A l i).2
        rwa [hp2] at h2

private theorem no_infinite_strict_desc_bdd_int (f : ℕ → ℤ) (B : ℤ)
    (hbdd : ∀ l : ℕ, B ≤ f l) (hdesc : ∀ ⦃l₁ l₂ : ℕ⦄, l₁ < l₂ → f l₂ < f l₁) : False := by
  have hle : ∀ l : ℕ, f l ≤ f 0 - (l : ℤ) := by
    intro l
    induction l with
    | zero => simp
    | succ l' ih =>
      have hlt : f (l' + 1) < f l' := hdesc (Nat.lt_succ_self l')
      push_cast
      omega
  let K : ℕ := (f 0 - B).toNat + 1
  have h1 := hle K
  have h2 := hbdd K
  have h0 := hbdd 0
  omega

/-- **Lemma `lem:compatible`** (`main.tex:1222-1263`):
There exists a sequence compatible with `p` for `c` iff there exist `a₀, step : Fin d → ℤ`
with `step ≠ 0`, `A_{p,c} a₀ ≥ b_{p,c}`, `A_{p,c} step ≥ 0`, `B_p step ≫ 0`,
`u_j^T a₀ ≈_{e_j} v_j^T (a₀ + step) + w_j^T c + d_j`, and `e_j ∣ u_j^T step`, `e_j ∣ v_j^T step`.
-/
theorem presburger_compatible_iff_arith_prog {d m n k : ℕ}
    (sys : PresburgerSystem d m n k) (p : PresburgerProfile n) (c : Fin m → ℤ) :
    (∃ a, sys.CompatibleSeq p c a) ↔
      ∃ (a₀ step : Fin d → ℤ),
        step ≠ 0 ∧
        sys.MatrixAOK p c a₀ ∧
        sys.MatrixADirOK p step ∧
        sys.MatrixBPos p step ∧
        (∀ j : Fin k,
          sys.ModHolds c j a₀ (a₀ + step) ∧
          sys.modVal j ∣ intDot (sys.u j) step ∧
          sys.modVal j ∣ intDot (sys.v j) step) := by
  classical
  rw [presburger_compatible_iff_matrices]
  constructor
  · rintro ⟨a, ha_inj, ha_mod, ha_A, ha_B⟩
    -- Step 1: Pigeonhole on remainders of `(u_j^T a_l, v_j^T a_l) mod e_j`
    let remColor : ℕ → ∀ j : Fin k, Fin (sys.modPred j + 1) × Fin (sys.modPred j + 1) :=
      fun l j =>
        let eZ : ℤ := sys.modVal j
        have hePos : (0 : ℤ) < eZ := by dsimp only [eZ, PresburgerSystem.modVal]; omega
        (⟨(intDot (sys.u j) (a l) % eZ).toNat, by
            have h1 := Int.emod_nonneg (intDot (sys.u j) (a l)) (ne_of_gt hePos)
            have h2 := Int.emod_lt_of_pos (intDot (sys.u j) (a l)) hePos
            dsimp only [eZ, PresburgerSystem.modVal] at h1 h2 ⊢; omega⟩,
         ⟨(intDot (sys.v j) (a l) % eZ).toNat, by
            have h1 := Int.emod_nonneg (intDot (sys.v j) (a l)) (ne_of_gt hePos)
            have h2 := Int.emod_lt_of_pos (intDot (sys.v j) (a l)) hePos
            dsimp only [eZ, PresburgerSystem.modVal] at h1 h2 ⊢; omega⟩)
    obtain ⟨remC, φ₁, hφ₁, hrem⟩ := pigeonhole_subseq remColor
    let a₁ : ℕ → Fin d → ℤ := fun l => a (φ₁ l)
    -- Step 2: Ramsey on monotonicity of all `2n` bounded rows of `A_{p,c}`
    let monoCol : ℕ → ℕ → (Fin n → Bool × Bool) := fun l₁ l₂ i =>
      (decide (sys.f i (a₁ l₂) ≤ sys.f i (a₁ l₁)),
       decide (intDot (sys.s i) (a₁ l₁) ≤ intDot (sys.s i) (a₁ l₂)))
    obtain ⟨mc, φ₂, hφ₂, hmc⟩ := ramsey_subseq monoCol
    let a₂ : ℕ → Fin d → ℤ := fun l => a₁ (φ₂ l)
    have hmc_f : ∀ i : Fin n, (p i).1 ≠ ⊤ →
        ∀ ⦃l₁ l₂ : ℕ⦄, l₁ < l₂ → sys.f i (a₂ l₂) ≤ sys.f i (a₂ l₁) := by
      intro i hp1 l₁ l₂ hl
      cases hmc1 : (mc i).1 with
      | true =>
        have h := congrArg Prod.fst (congrFun (hmc hl) i)
        simp only [monoCol, hmc1, decide_eq_true_eq] at h
        exact h
      | false =>
        cases hp1' : (p i).1 with
        | top => exact absurd hp1' hp1
        | coe u =>
          exfalso
          refine no_infinite_strict_desc_bdd_int (fun l => -sys.f i (a₂ l)) (-u) ?_ ?_
          · intro l
            have hA := (ha_A (φ₁ (φ₂ l)) i).1
            rw [hp1'] at hA
            dsimp only [a₂, a₁]; linarith
          · intro r₁ r₂ hr
            have h := congrArg Prod.fst (congrFun (hmc hr) i)
            simp only [monoCol, hmc1, decide_eq_false_iff_not, not_le] at h
            dsimp only [a₂]; linarith
    have hmc_s : ∀ i : Fin n, (p i).2 ≠ ⊤ →
        ∀ ⦃l₁ l₂ : ℕ⦄, l₁ < l₂ → intDot (sys.s i) (a₂ l₁) ≤ intDot (sys.s i) (a₂ l₂) := by
      intro i hp2 l₁ l₂ hl
      cases hmc2 : (mc i).2 with
      | true =>
        have h := congrArg Prod.snd (congrFun (hmc hl) i)
        simp only [monoCol, hmc2, decide_eq_true_eq] at h
        exact h
      | false =>
        cases hp2' : (p i).2 with
        | top => exact absurd hp2' hp2
        | coe b =>
          exfalso
          refine no_infinite_strict_desc_bdd_int
            (fun l => intDot (sys.s i) (a₂ l)) (b - intDot (sys.t i) c - sys.h i) ?_ ?_
          · intro l
            have hA := (ha_A (φ₁ (φ₂ l)) i).2
            rw [hp2'] at hA
            dsimp only [PresburgerSystem.g, a₂, a₁] at hA ⊢; linarith
          · intro r₁ r₂ hr
            have h := congrArg Prod.snd (congrFun (hmc hr) i)
            simp only [monoCol, hmc2, decide_eq_false_iff_not, not_le] at h
            exact h
    -- Step 3: Pick `l₁ ≥ 1` where `B_p (a₂ l₁) > B_p (a₂ 0)` coordinatewise
    let M : ℤ := 1 + (List.finRange n).foldl (fun acc i => max acc (intDot (sys.s i) (a₂ 0))) 0
    have hM_gt : ∀ i : Fin n, intDot (sys.s i) (a₂ 0) < M := by
      have hfold : ∀ (l : List (Fin n)) (init : ℕ → ℤ) (x₀ : ℤ),
          ∀ (g : Fin n → ℤ), x₀ ≤ l.foldl (fun acc i => max acc (g i)) x₀ ∧
          ∀ i ∈ l, g i ≤ l.foldl (fun acc i => max acc (g i)) x₀ := by
        intro l _ x₀ g
        induction l generalizing x₀ with
        | nil => exact ⟨le_refl _, fun _ h => by simp at h⟩
        | cons x rest ih =>
          simp only [List.foldl_cons, List.mem_cons]
          obtain ⟨h1, h2⟩ := ih (max x₀ (g x))
          refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_⟩
          rcases hy with rfl | hy'
          · exact le_trans (le_max_right _ _) h1
          · exact h2 y hy'
      intro i
      have hle := (hfold (List.finRange n) (fun _ => 0) 0 (fun j => intDot (sys.s j) (a₂ 0))).2
        i (List.mem_finRange i)
      dsimp only [M]; linarith
    obtain ⟨N, hN⟩ := ha_B M
    let l₁ : ℕ := max 1 N
    have hl₁_pos : 0 < l₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hidx_lt : φ₁ (φ₂ 0) < φ₁ (φ₂ l₁) := hφ₁ (hφ₂ hl₁_pos)
    have hidx_ge : N ≤ φ₁ (φ₂ l₁) := le_trans (le_max_right 1 N)
      ((hφ₂.id_le l₁).trans (hφ₁.id_le (φ₂ l₁)))
    let a₀ : Fin d → ℤ := a₂ 0
    let step : Fin d → ℤ := a₂ l₁ - a₂ 0
    refine ⟨a₀, step, ?_, ha_A (φ₁ (φ₂ 0)), ?_, ?_, ?_⟩
    · intro h0
      have heq : a₂ l₁ = a₂ 0 := sub_eq_zero.mp h0
      exact ne_of_lt hidx_lt (ha_inj heq.symm)
    · intro i
      refine ⟨fun hp1 => ?_, fun hp2 => ?_⟩
      · have hle := hmc_f i hp1 hl₁_pos
        dsimp only [PresburgerSystem.f, step] at hle ⊢
        rw [intDot_sub]; linarith
      · have hle := hmc_s i hp2 hl₁_pos
        dsimp only [step]
        rw [intDot_sub]; linarith
    · intro i hp2
      have hge := hN (φ₁ (φ₂ l₁)) hidx_ge i hp2
      have hlt := hM_gt i
      dsimp only [step, a₂, a₁] at hlt ⊢
      rw [intDot_sub]; linarith
    · intro j
      have hadd : a₀ + step = a₂ l₁ := by simp [a₀, step]
      refine ⟨?_, ?_, ?_⟩
      · rw [hadd]
        exact ha_mod hidx_lt j
      · have hr0 := congrArg Prod.fst (congrFun (hrem (φ₂ 0)) j)
        have hr1 := congrArg Prod.fst (congrFun (hrem (φ₂ l₁)) j)
        have heq_mod : intDot (sys.u j) (a₂ l₁) % sys.modVal j =
            intDot (sys.u j) (a₂ 0) % sys.modVal j := by
          have hv : ((intDot (sys.u j) (a₂ l₁) % sys.modVal j).toNat) =
              ((intDot (sys.u j) (a₂ 0) % sys.modVal j).toNat) := by
            have := congrArg Fin.val (hr1.trans hr0.symm)
            simpa [remColor, a₂, a₁] using this
          have hePos : (0 : ℤ) < sys.modVal j := by dsimp only [PresburgerSystem.modVal]; omega
          have hnn0 := Int.emod_nonneg (intDot (sys.u j) (a₂ 0)) (ne_of_gt hePos)
          have hnn1 := Int.emod_nonneg (intDot (sys.u j) (a₂ l₁)) (ne_of_gt hePos)
          omega
        dsimp only [step]; rw [intDot_sub]
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, heq_mod, sub_self, Int.zero_emod]
      · have hr0 := congrArg Prod.snd (congrFun (hrem (φ₂ 0)) j)
        have hr1 := congrArg Prod.snd (congrFun (hrem (φ₂ l₁)) j)
        have heq_mod : intDot (sys.v j) (a₂ l₁) % sys.modVal j =
            intDot (sys.v j) (a₂ 0) % sys.modVal j := by
          have hv : ((intDot (sys.v j) (a₂ l₁) % sys.modVal j).toNat) =
              ((intDot (sys.v j) (a₂ 0) % sys.modVal j).toNat) := by
            have := congrArg Fin.val (hr1.trans hr0.symm)
            simpa [remColor, a₂, a₁] using this
          have hePos : (0 : ℤ) < sys.modVal j := by dsimp only [PresburgerSystem.modVal]; omega
          have hnn0 := Int.emod_nonneg (intDot (sys.v j) (a₂ 0)) (ne_of_gt hePos)
          have hnn1 := Int.emod_nonneg (intDot (sys.v j) (a₂ l₁)) (ne_of_gt hePos)
          omega
        dsimp only [step]; rw [intDot_sub]
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, heq_mod, sub_self, Int.zero_emod]
  · rintro ⟨a₀, step, hstep_ne, hA0, hAdir, hBpos, hmod⟩
    let a : ℕ → Fin d → ℤ := fun l i => a₀ i + (l : ℤ) * step i
    refine ⟨a, ?_, ?_, ?_, ?_⟩
    · intro l₁ l₂ heq
      have hex : ∃ idx : Fin d, step idx ≠ 0 := by
        by_contra hall; push Not at hall
        exact hstep_ne (funext hall)
      obtain ⟨idx, hidx⟩ := hex
      have h := congrFun heq idx
      dsimp only [a] at h
      have hmul : ((l₁ : ℤ) - (l₂ : ℤ)) * step idx = 0 := by linarith
      have hdiff : (l₁ : ℤ) - (l₂ : ℤ) = 0 := (mul_eq_zero.mp hmul).resolve_right hidx
      omega
    · intro l₁ l₂ _ j
      obtain ⟨hm0, hu, hv⟩ := hmod j
      have hdiff :
          (intDot (sys.u j) (a l₁) -
            (intDot (sys.v j) (a l₂) + intDot (sys.w j) c + sys.dConst j)) -
          (intDot (sys.u j) a₀ -
            (intDot (sys.v j) (a₀ + step) + intDot (sys.w j) c + sys.dConst j)) =
          (l₁ : ℤ) * intDot (sys.u j) step - ((l₂ : ℤ) - 1) * intDot (sys.v j) step := by
        have ha1 : intDot (sys.u j) (a l₁) =
            intDot (sys.u j) a₀ + (l₁ : ℤ) * intDot (sys.u j) step := by
          have : a l₁ = a₀ + fun i => (l₁ : ℤ) * step i := rfl
          rw [this, intDot_add, intDot_smul]
        have ha2 : intDot (sys.v j) (a l₂) =
            intDot (sys.v j) a₀ + (l₂ : ℤ) * intDot (sys.v j) step := by
          have : a l₂ = a₀ + fun i => (l₂ : ℤ) * step i := rfl
          rw [this, intDot_add, intDot_smul]
        rw [ha1, ha2, intDot_add]; ring
      have hdvd_shift : sys.modVal j ∣
          ((intDot (sys.u j) (a l₁) -
              (intDot (sys.v j) (a l₂) + intDot (sys.w j) c + sys.dConst j)) -
           (intDot (sys.u j) a₀ -
              (intDot (sys.v j) (a₀ + step) + intDot (sys.w j) c + sys.dConst j))) := by
        rw [hdiff]
        exact dvd_sub (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
      have hiff : (sys.modVal j ∣
            (intDot (sys.u j) (a l₁) -
              (intDot (sys.v j) (a l₂) + intDot (sys.w j) c + sys.dConst j))) ↔
          (sys.modVal j ∣
            (intDot (sys.u j) a₀ -
              (intDot (sys.v j) (a₀ + step) + intDot (sys.w j) c + sys.dConst j))) :=
        dvd_iff_dvd_of_dvd_sub hdvd_shift
      dsimp only [PresburgerSystem.ModHolds] at hm0 ⊢
      cases hme : sys.modEq j
      · simp only [hme, Bool.false_eq_true, ↓reduceIte] at hm0 ⊢
        exact fun h => hm0 (hiff.mp h)
      · simp only [hme, ↓reduceIte] at hm0 ⊢
        exact hiff.mpr hm0
    · intro l i
      have ha_eq : a l = a₀ + fun r => (l : ℤ) * step r := rfl
      constructor
      · cases hp1 : (p i).1 with
        | top => trivial
        | coe u =>
          have h0 := (hA0 i).1; rw [hp1] at h0
          have hdir := (hAdir i).1 (by rw [hp1]; simp)
          dsimp only [PresburgerSystem.f] at h0 hdir ⊢
          rw [ha_eq, intDot_add, intDot_smul]
          have hl0 : (0 : ℤ) ≤ (l : ℤ) := Int.natCast_nonneg l
          nlinarith
      · cases hp2 : (p i).2 with
        | top => trivial
        | coe b =>
          have h0 := (hA0 i).2; rw [hp2] at h0
          have hdir := (hAdir i).2 (by rw [hp2]; simp)
          dsimp only [PresburgerSystem.g] at h0 ⊢
          rw [ha_eq, intDot_add, intDot_smul]
          have hl0 : (0 : ℤ) ≤ (l : ℤ) := Int.natCast_nonneg l
          nlinarith
    · intro M
      let minBase : ℤ := (List.finRange n).foldl (fun acc i => min acc (intDot (sys.s i) a₀)) 0
      have hmin : ∀ i : Fin n, minBase ≤ intDot (sys.s i) a₀ := by
        have hfold : ∀ (l : List (Fin n)) (x₀ : ℤ),
            l.foldl (fun acc i => min acc (intDot (sys.s i) a₀)) x₀ ≤ x₀ ∧
            ∀ i ∈ l, l.foldl (fun acc i => min acc (intDot (sys.s i) a₀)) x₀ ≤
              intDot (sys.s i) a₀ := by
          intro l
          induction l with
          | nil => intro x₀; exact ⟨le_refl _, fun _ h => by simp at h⟩
          | cons x rest ih =>
            intro x₀
            simp only [List.foldl_cons, List.mem_cons]
            obtain ⟨h1, h2⟩ := ih (min x₀ (intDot (sys.s x) a₀))
            refine ⟨le_trans h1 (min_le_left _ _), fun y hy => ?_⟩
            rcases hy with rfl | hy'
            · exact le_trans h1 (min_le_right _ _)
            · exact h2 y hy'
        exact fun i => (hfold (List.finRange n) 0).2 i (List.mem_finRange i)
      refine ⟨(M - minBase).toNat, fun l hl i hi => ?_⟩
      have hpos : 1 ≤ intDot (sys.s i) step := by have := hBpos i hi; omega
      have ha_eq : a l = a₀ + fun r => (l : ℤ) * step r := rfl
      rw [ha_eq, intDot_add, intDot_smul]
      have hmi := hmin i
      have hlZ : M - minBase ≤ (l : ℤ) := by omega
      nlinarith

end Papers.arxiv_2311_04031
