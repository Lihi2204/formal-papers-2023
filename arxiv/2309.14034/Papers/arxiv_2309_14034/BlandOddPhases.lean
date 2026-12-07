module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Disser, Nils Mosis, "A unified worst
   case for classical simplex and policy iteration pivot rules", arXiv:2309.14034 (v2),
   https://arxiv.org/abs/2309.14034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14034.BlandMDP

/-!
# Odd Canonical Phases (Definition 11 and Lemma 12)

This module formalizes sequential application of edge switch lists (`applySwitchList`,
`switchTrace`), **Definition 11** (`oddPhase1` through `oddPhase7`, `oddCanonicalSwitches`),
exact intermediate policy characterizations after each phase and prefix, and **Lemma 12**
(`oddPhases_result_in_next_canonical`) from Disser and Mosis (`arXiv:2309.14034v2`, Section 3).

## Main declarations

* `applySwitchList`, `switchTrace`, `applySwitchList_append`, `applySwitchList_eq_of_forall_ne`,
  `applySwitchList_snoc_self`, `applySwitchList_snoc_of_ne`, `isChain_switchTrace`.
* `oddPhase1`, `oddPhase2`, `oddPhase3`, `oddPhase4Prefix`, `oddPhase4`, `oddPhase5`,
  `oddPhase6Prefix`, `oddPhase6Suffix`, `oddPhase6`, `oddPhase7`, `oddCanonicalSwitches`,
  `oddCanonicalSwitches_nonempty`.
* Intermediate policy definitions and characterizations: `oddAfterPhase1`, `oddAfterPhase2`,
  `oddAfterPhase3Enter`, `oddAfterPhase3`, `oddAfterPhase4Prefix`, `oddAfterPhase4`,
  `oddAfterPhase5`, `oddAfterPhase6Prefix`, `oddAfterPhase6`, `oddAfterPhase7`.
* `oddPhases_result_in_next_canonical` (Lemma 12).

## Source correspondence

* `main_arXiv.tex`: Definition 11 (`\label{canonical phases odd}`,
  lines 578-591) and Lemma 12 (`\label{odd phases result in next canonical}`, lines 869-950).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_14034

/-! ### Part 1: Sequential Switch Application and Traces -/

section SwitchLists

variable {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA]

/-- Sequential application of a list of agent edges `es` to a policy `π`. -/
def applySwitchList (G : MDP VA VR) (π : Policy G) : List G.AgentEdge → Policy G
  | [] => π
  | e :: es => applySwitchList G (G.applySwitch π e.1.1 e.1.2 e.2) es

theorem applySwitchList_def (G : MDP VA VR) (π : Policy G) :
    applySwitchList G π = fun es ↦ match es with
      | [] => π
      | e :: es => applySwitchList G (G.applySwitch π e.1.1 e.1.2 e.2) es := by
  funext es; cases es <;> rfl

@[simp, grind =]
theorem applySwitchList_nil (G : MDP VA VR) (π : Policy G) :
    applySwitchList G π [] = π := by
  rfl

@[simp, grind =]
theorem applySwitchList_cons (G : MDP VA VR) (π : Policy G) (e : G.AgentEdge)
    (es : List G.AgentEdge) :
    applySwitchList G π (e :: es) =
      applySwitchList G (G.applySwitch π e.1.1 e.1.2 e.2) es := by
  rfl

@[simp]
theorem applySwitchList_append (G : MDP VA VR) (π : Policy G) (l₁ l₂ : List G.AgentEdge) :
    applySwitchList G π (l₁ ++ l₂) =
      applySwitchList G (applySwitchList G π l₁) l₂ := by
  induction l₁ generalizing π with
  | nil => rfl
  | cons e l₁ ih => simp [ih]

theorem applySwitchList_eq_of_forall_ne (G : MDP VA VR) (π : Policy G) (es : List G.AgentEdge)
    {w : VA} (h : ∀ e ∈ es, e.1.1 ≠ w) :
    applySwitchList G π es w = π w := by
  induction es generalizing π with
  | nil => rfl
  | cons e es ih =>
    have he : e.1.1 ≠ w := h e (List.mem_cons_self)
    have hes : ∀ e' ∈ es, e'.1.1 ≠ w := fun e' he' ↦ h e' (List.mem_cons_of_mem e he')
    rw [applySwitchList_cons, ih _ hes, MDP.applySwitch_apply]
    simp only [Ne.symm he, ↓reduceIte]

theorem applySwitchList_snoc_self (G : MDP VA VR) (π : Policy G) (es : List G.AgentEdge)
    (e : G.AgentEdge) :
    applySwitchList G π (es ++ [e]) e.1.1 = e.1.2 := by
  rw [applySwitchList_append, applySwitchList_cons, applySwitchList_nil, MDP.applySwitch_apply]
  simp only [↓reduceIte]

theorem applySwitchList_snoc_of_ne (G : MDP VA VR) (π : Policy G) (es : List G.AgentEdge)
    (e : G.AgentEdge) {w : VA} (hw : w ≠ e.1.1) :
    applySwitchList G π (es ++ [e]) w = applySwitchList G π es w := by
  rw [applySwitchList_append, applySwitchList_cons, applySwitchList_nil, MDP.applySwitch_apply]
  simp only [hw, ↓reduceIte]

theorem applySwitchList_eq_of_split (G : MDP VA VR) (π : Policy G) (l₁ l₂ : List G.AgentEdge)
    (e : G.AgentEdge) (h : ∀ e' ∈ l₂, e'.1.1 ≠ e.1.1) :
    applySwitchList G π (l₁ ++ e :: l₂) e.1.1 = e.1.2 := by
  rw [applySwitchList_append, applySwitchList_cons,
    applySwitchList_eq_of_forall_ne G _ l₂ h, MDP.applySwitch_apply]
  simp only [↓reduceIte]

/-- List of intermediate policies visited by applying `es` sequentially starting from `π`. -/
def switchTrace (G : MDP VA VR) (π : Policy G) : List G.AgentEdge → List (Policy G)
  | [] => [π]
  | e :: es => π :: switchTrace G (G.applySwitch π e.1.1 e.1.2 e.2) es

theorem switchTrace_def (G : MDP VA VR) (π : Policy G) :
    switchTrace G π = fun es ↦ match es with
      | [] => [π]
      | e :: es => π :: switchTrace G (G.applySwitch π e.1.1 e.1.2 e.2) es := by
  funext es; cases es <;> rfl

@[simp, grind =]
theorem switchTrace_nil (G : MDP VA VR) (π : Policy G) :
    switchTrace G π [] = [π] := by
  rfl

@[simp, grind =]
theorem switchTrace_cons (G : MDP VA VR) (π : Policy G) (e : G.AgentEdge)
    (es : List G.AgentEdge) :
    switchTrace G π (e :: es) =
      π :: switchTrace G (G.applySwitch π e.1.1 e.1.2 e.2) es := by
  rfl

theorem switchTrace_ne_nil (G : MDP VA VR) (π : Policy G) (es : List G.AgentEdge) :
    switchTrace G π es ≠ [] := by
  cases es <;> simp

@[simp]
theorem switchTrace_head (G : MDP VA VR) (π : Policy G) (es : List G.AgentEdge) :
    (switchTrace G π es).head (switchTrace_ne_nil G π es) = π := by
  cases es <;> simp

@[simp]
theorem switchTrace_getLast (G : MDP VA VR) (π : Policy G) (es : List G.AgentEdge) :
    (switchTrace G π es).getLast (switchTrace_ne_nil G π es) = applySwitchList G π es := by
  induction es generalizing π with
  | nil => simp
  | cons e es ih =>
    dsimp only [switchTrace]
    rw [List.getLast_cons (switchTrace_ne_nil G _ es), ih, applySwitchList_cons]

@[simp]
theorem switchTrace_length (G : MDP VA VR) (π : Policy G) (es : List G.AgentEdge) :
    (switchTrace G π es).length = es.length + 1 := by
  induction es generalizing π with
  | nil => simp
  | cons e es ih => simp [ih]

/-- Chain criterion for `switchTrace`: if every split `es = l₁ ++ e :: l₂` satisfies `R` across
step `e`, then `switchTrace G π es` is an `R`-chain. -/
theorem isChain_switchTrace (G : MDP VA VR) (π : Policy G) (es : List G.AgentEdge)
    (R : Policy G → Policy G → Prop)
    (hstep : ∀ l₁ e l₂, es = l₁ ++ e :: l₂ →
      R (applySwitchList G π l₁)
        (G.applySwitch (applySwitchList G π l₁) e.1.1 e.1.2 e.2)) :
    (switchTrace G π es).IsChain R := by
  induction es generalizing π with
  | nil => exact List.isChain_singleton _
  | cons e es ih =>
    rw [switchTrace_cons]
    refine (ih (G.applySwitch π e.1.1 e.1.2 e.2) fun l₁ e' l₂ heq ↦ ?_).cons fun y hy ↦ ?_
    · have heq' : e :: es = (e :: l₁) ++ e' :: l₂ := by simp [heq]
      simpa using hstep (e :: l₁) e' l₂ heq'
    · rw [List.head?_eq_some_head (switchTrace_ne_nil G _ es), switchTrace_head] at hy
      obtain rfl := Option.mem_some_iff.mp hy
      simpa using hstep [] e es rfl

end SwitchLists

/-! ### Part 2: Canonical Phases for Odd `x` (Definition 11) -/

section CanonicalPhasesOdd

private noncomputable def boardList (n : ℕ) (hn : 1 ≤ n) :
    ∀ k : ℕ, k ≤ n → List (blandMDP n hn).AgentEdge
  | 0, _ => []
  | k + 1, hk => boardList n hn k (by omega) ++ [boardEdge (hn := hn) ⟨k, by omega⟩]

private lemma boardList_zero (n : ℕ) (hn : 1 ≤ n) (hk : 0 ≤ n) :
    boardList n hn 0 hk = [] := by
  rfl

private lemma boardList_succ (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k + 1 ≤ n) :
    boardList n hn (k + 1) hk =
      boardList n hn k (by omega) ++ [boardEdge (hn := hn) ⟨k, by omega⟩] := by
  rfl

private lemma mem_boardList_iff {n : ℕ} {hn : 1 ≤ n} {k : ℕ} (hk : k ≤ n)
    (e : (blandMDP n hn).AgentEdge) :
    e ∈ boardList n hn k hk ↔ ∃ j : Fin n, j.1 < k ∧ e = boardEdge (hn := hn) j := by
  induction k with
  | zero => simp [boardList_zero]
  | succ k ih =>
    rw [boardList_succ, List.mem_append, List.mem_singleton, ih (by omega)]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨⟨k, by omega⟩, Nat.lt_succ_self k, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hjk : j.1 = k
      · exact Or.inr (congrArg (boardEdge (hn := hn)) (Fin.ext hjk))
      · exact Or.inl ⟨j, by omega, rfl⟩

private lemma applySwitchList_boardList_lt {n : ℕ} {hn : 1 ≤ n}
    (π : Policy (blandMDP n hn)) {k : ℕ} (hk : k ≤ n) {j : Fin n} (hj : j.1 < k) :
    applySwitchList (blandMDP n hn) π (boardList n hn k hk) (.a j) = Sum.inl .t := by
  induction k generalizing π with
  | zero => omega
  | succ k ih =>
    rw [boardList_succ]
    by_cases hjk : j.1 = k
    · have heq : j = ⟨k, by omega⟩ := Fin.ext hjk
      rw [heq]
      have h := applySwitchList_snoc_self (blandMDP n hn) π (boardList n hn k (by omega))
        (boardEdge (hn := hn) ⟨k, by omega⟩)
      rw [boardEdge_val] at h
      exact h
    · have hne : BlandVertex.a j ≠ (boardEdge (hn := hn) ⟨k, by omega⟩).1.1 := by
        rw [boardEdge_val]
        simp [Fin.ext_iff, hjk]
      rw [applySwitchList_snoc_of_ne (blandMDP n hn) π _ _ hne]
      exact ih π (by omega) (by omega)

private lemma applySwitchList_boardList_of_ne {n : ℕ} {hn : 1 ≤ n}
    (π : Policy (blandMDP n hn)) {k : ℕ} (hk : k ≤ n) {w : BlandVertex n}
    (hw : ∀ j : Fin n, j.1 < k → w ≠ .a j) :
    applySwitchList (blandMDP n hn) π (boardList n hn k hk) w = π w := by
  refine applySwitchList_eq_of_forall_ne (blandMDP n hn) π _ fun e he ↦ ?_
  obtain ⟨j, hj, rfl⟩ := (mem_boardList_iff hk e).mp he
  rw [boardEdge_val]
  exact (hw j hj).symm

private noncomputable def stayListRev (n : ℕ) (hn : 1 ≤ n) :
    ∀ k : ℕ, k ≤ n → List (blandMDP n hn).AgentEdge
  | 0, _ => []
  | k + 1, hk => stayEdge (hn := hn) ⟨k, by omega⟩ :: stayListRev n hn k (by omega)

private noncomputable def stayListPrefix (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    ∀ m : ℕ, k ≤ m → m ≤ n → List (blandMDP n hn).AgentEdge
  | 0, _, _ => []
  | m + 1, hkm, hm =>
    if h : k ≤ m then
      stayEdge (hn := hn) ⟨m, by omega⟩ :: stayListPrefix n hn k m h (by omega)
    else []

private lemma stayListPrefix_self (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n) :
    stayListPrefix n hn k k le_rfl hk = [] := by
  cases k with
  | zero => rfl
  | succ k => simp [stayListPrefix]

private lemma stayListPrefix_zero (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : m ≤ n) :
    stayListPrefix n hn 0 m (Nat.zero_le m) hm = stayListRev n hn m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [stayListPrefix, stayListRev, ih (by omega)]

private lemma stayListPrefix_step (n : ℕ) (hn : 1 ≤ n) {k m : ℕ} (hkm : k < m) (hm : m ≤ n) :
    stayListPrefix n hn k m (by omega) hm =
      stayListPrefix n hn (k + 1) m hkm hm ++ [stayEdge (hn := hn) ⟨k, by omega⟩] := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hkm' : k = m
    · subst hkm'
      simp [stayListPrefix, stayListPrefix_self]
    · have hlt : k < m := by omega
      have h1 : k ≤ m := by omega
      have h2 : k + 1 ≤ m := by omega
      simp only [stayListPrefix, h1, h2, ↓reduceDIte, List.cons_append]
      congr 1
      exact ih hlt (by omega)

private lemma mem_stayListPrefix_iff {n : ℕ} {hn : 1 ≤ n} {k m : ℕ} (hkm : k ≤ m)
    (hm : m ≤ n) (e : (blandMDP n hn).AgentEdge) :
    e ∈ stayListPrefix n hn k m hkm hm ↔
      ∃ j : Fin n, k ≤ j.1 ∧ j.1 < m ∧ e = stayEdge (hn := hn) j := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [stayListPrefix]
  | succ m ih =>
    by_cases h : k ≤ m
    · simp only [stayListPrefix, h, ↓reduceDIte, List.mem_cons, ih h (by omega)]
      constructor
      · rintro (rfl | ⟨j, hj1, hj2, rfl⟩)
        · exact ⟨⟨m, by omega⟩, h, Nat.lt_succ_self m, rfl⟩
        · exact ⟨j, hj1, by omega, rfl⟩
      · rintro ⟨j, hj1, hj2, rfl⟩
        by_cases hjm : j.1 = m
        · exact Or.inl (congrArg (stayEdge (hn := hn)) (Fin.ext hjm))
        · exact Or.inr ⟨j, hj1, by omega, rfl⟩
    · have hk_eq : k = m + 1 := by omega
      subst hk_eq
      rw [stayListPrefix_self]
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro x hx1 hx2
      omega

private lemma stayListPrefix_append_stayListRev (n : ℕ) (hn : 1 ≤ n) {k m : ℕ} (hkm : k ≤ m)
    (hm : m ≤ n) :
    stayListPrefix n hn k m hkm hm ++ stayListRev n hn k (by omega) =
      stayListRev n hn m hm := by
  induction k with
  | zero => rw [stayListPrefix_zero, stayListRev, List.append_nil]
  | succ k ih =>
    change stayListPrefix n hn (k + 1) m hkm hm ++
        (stayEdge (hn := hn) ⟨k, by omega⟩ :: stayListRev n hn k (by omega)) =
      stayListRev n hn m hm
    rw [← List.singleton_append, ← List.append_assoc, ← stayListPrefix_step n hn (by omega) hm]
    exact ih (by omega)

private lemma applySwitchList_stayListPrefix_ge_lt {n : ℕ} {hn : 1 ≤ n}
    (π : Policy (blandMDP n hn)) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n) {j : Fin n}
    (hj1 : k ≤ j.1) (hj2 : j.1 < m) :
    applySwitchList (blandMDP n hn) π (stayListPrefix n hn k m hkm hm) (.b j) =
      Sum.inl (bNext j) := by
  induction m generalizing π with
  | zero => omega
  | succ m ih =>
    have h : k ≤ m := by omega
    simp only [stayListPrefix, h, ↓reduceDIte, applySwitchList_cons]
    by_cases hjm : j.1 = m
    · have hne : ∀ e ∈ stayListPrefix n hn k m h (by omega), e.1.1 ≠ .b j := by
        intro e he
        obtain ⟨r, _, hr2, rfl⟩ := (mem_stayListPrefix_iff h (by omega) e).mp he
        simp only [stayEdge_val, ne_eq, BlandVertex.b.injEq, Fin.ext_iff]
        omega
      have hj_eq : (BlandVertex.b j : BlandVertex n) = .b ⟨m, by omega⟩ :=
        congrArg BlandVertex.b (Fin.ext hjm)
      rw [applySwitchList_eq_of_forall_ne (blandMDP n hn) _ _ hne, MDP.applySwitch_apply,
        stayEdge_val]
      simp only [hj_eq, ↓reduceIte]
      exact congrArg Sum.inl (congrArg bNext (Fin.ext hjm.symm))
    · exact ih _ h (by omega) (by omega)

private lemma applySwitchList_stayListPrefix_of_ne {n : ℕ} {hn : 1 ≤ n}
    (π : Policy (blandMDP n hn)) {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n) {w : BlandVertex n}
    (hw : ∀ j : Fin n, k ≤ j.1 → j.1 < m → w ≠ .b j) :
    applySwitchList (blandMDP n hn) π (stayListPrefix n hn k m hkm hm) w = π w := by
  refine applySwitchList_eq_of_forall_ne (blandMDP n hn) π _ fun e he ↦ ?_
  obtain ⟨j, hj1, hj2, rfl⟩ := (mem_stayListPrefix_iff hkm hm e).mp he
  rw [stayEdge_val]
  exact (hw j hj1 hj2).symm

/-- **Phase 1** of **Definition 11**: if `x_{ℓ+1} = 1`, activate `leave(ℓ)`. -/
noncomputable def oddPhase1 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    List (blandMDP n hn).AgentEdge :=
  let hl : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  if bitOf x (luz x + 1) then [leaveEdge (hn := hn) ⟨luz x, hl⟩] else []

/-- **Phase 2** of **Definition 11**: if `x_{ℓ+1} = 1` or `ℓ > msb x`, activate `stay(ℓ - 1)`. -/
noncomputable def oddPhase2 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : List (blandMDP n hn).AgentEdge :=
  let hl : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let hpos : 0 < luz x := luz_pos_of_odd hodd
  if bitOf x (luz x + 1) ∨ msb x < luz x then
    [stayEdge (hn := hn) ⟨luz x - 1, by omega⟩]
  else []

/-- **Phase 3** of **Definition 11**: activate `enter(ℓ)` and `travel(ℓ)`. -/
noncomputable def oddPhase3 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    List (blandMDP n hn).AgentEdge :=
  let hl : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  [enterEdge (hn := hn) ⟨luz x, hl⟩, travelEdge (hn := hn) ⟨luz x, hl⟩]

/-- Prefix of length `k ≤ luz x - 1` of **Phase 4** (`board(0), ..., board(k - 1)`). -/
noncomputable def oddPhase4Prefix (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (k : ℕ) (hk : k ≤ luz x - 1) : List (blandMDP n hn).AgentEdge :=
  have hl : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  boardList n hn k (by omega)

/-- **Phase 4** of **Definition 11**: activate `board(j)` for `0 ≤ j < luz x - 1` in increasing
order. -/
noncomputable def oddPhase4 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    List (blandMDP n hn).AgentEdge :=
  oddPhase4Prefix n hn x hx1 (luz x - 1) le_rfl

/-- **Phase 5** of **Definition 11**: activate `skip(ℓ - 1)`. -/
noncomputable def oddPhase5 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : List (blandMDP n hn).AgentEdge :=
  let hl : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  let hpos : 0 < luz x := luz_pos_of_odd hodd
  [skipEdge (hn := hn) ⟨luz x - 1, by omega⟩]

/-- Executed prefix of **Phase 6** containing `stay(j)` for `k ≤ j < luz x - 2` in decreasing
order. -/
noncomputable def oddPhase6Prefix (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (k : ℕ) (hk : k ≤ luz x - 2) : List (blandMDP n hn).AgentEdge :=
  have hl : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  stayListPrefix n hn k (luz x - 2) hk (by omega)

/-- Remaining suffix of **Phase 6** containing `stay(j)` for `j < k` in decreasing order. -/
noncomputable def oddPhase6Suffix (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (k : ℕ) (hk : k ≤ luz x - 2) : List (blandMDP n hn).AgentEdge :=
  have hl : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  stayListRev n hn k (by omega)

/-- **Phase 6** of **Definition 11**: activate `stay(j)` for `0 ≤ j < luz x - 2` in decreasing
order. -/
noncomputable def oddPhase6 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    List (blandMDP n hn).AgentEdge :=
  oddPhase6Suffix n hn x hx1 (luz x - 2) le_rfl

/-- **Phase 7** of **Definition 11**: if `luz x = 1` (`1`-indexed `ℓ₀(x) = 2`), activate
`leave(0)`. -/
noncomputable def oddPhase7 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) : List (blandMDP n hn).AgentEdge :=
  if luz x = 1 then [leaveEdge (hn := hn) ⟨0, hn⟩] else []

/-- Full concatenation of all 7 canonical phases for odd `x` with `x + 1 < 2 ^ n`
(**Definition 11**, `main_arXiv.tex:578-591`). -/
noncomputable def oddCanonicalSwitches (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : List (blandMDP n hn).AgentEdge :=
  oddPhase1 n hn x hx1 ++ oddPhase2 n hn x hx1 hodd ++ oddPhase3 n hn x hx1 ++
    oddPhase4 n hn x hx1 ++ oddPhase5 n hn x hx1 hodd ++ oddPhase6 n hn x hx1 ++
    oddPhase7 n hn x

theorem oddPhase1_def (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    oddPhase1 n hn x hx1 =
      if bitOf x (luz x + 1) then
        [leaveEdge (hn := hn) ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩]
      else [] := by
  rfl

theorem oddPhase2_def (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) :
    oddPhase2 n hn x hx1 hodd =
      if bitOf x (luz x + 1) ∨ msb x < luz x then
        [stayEdge (hn := hn) ⟨luz x - 1, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
          have := luz_pos_of_odd hodd; omega⟩]
      else [] := by
  rfl

theorem oddPhase3_def (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    oddPhase3 n hn x hx1 =
      [enterEdge (hn := hn) ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩,
        travelEdge (hn := hn) ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩] := by
  rfl

theorem oddPhase4Prefix_zero (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    oddPhase4Prefix n hn x hx1 0 (Nat.zero_le _) = [] := by
  rfl

theorem oddPhase4Prefix_succ (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    {k : ℕ} (hk : k + 1 ≤ luz x - 1) :
    oddPhase4Prefix n hn x hx1 (k + 1) hk =
      oddPhase4Prefix n hn x hx1 k (by omega) ++
        [boardEdge (hn := hn) ⟨k, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩] := by
  rfl

theorem oddPhase4_eq_prefix (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    oddPhase4 n hn x hx1 = oddPhase4Prefix n hn x hx1 (luz x - 1) le_rfl := by
  rfl

theorem oddPhase5_def (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) (hodd : x % 2 = 1) :
    oddPhase5 n hn x hx1 hodd =
      [skipEdge (hn := hn) ⟨luz x - 1, by
        have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
        have := luz_pos_of_odd hodd; omega⟩] := by
  rfl

theorem oddPhase6Prefix_self (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    oddPhase6Prefix n hn x hx1 (luz x - 2) le_rfl = [] :=
  stayListPrefix_self n hn _ _

theorem oddPhase6Prefix_zero (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    oddPhase6Prefix n hn x hx1 0 (Nat.zero_le _) = oddPhase6 n hn x hx1 :=
  stayListPrefix_zero n hn _ _

theorem oddPhase6Prefix_step (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    {k : ℕ} (hk : k < luz x - 2) :
    oddPhase6Prefix n hn x hx1 k (by omega) =
      oddPhase6Prefix n hn x hx1 (k + 1) hk ++
        [stayEdge (hn := hn) ⟨k, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩] :=
  stayListPrefix_step n hn hk _

theorem oddPhase6_split (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    {k : ℕ} (hk : k ≤ luz x - 2) :
    oddPhase6Prefix n hn x hx1 k hk ++ oddPhase6Suffix n hn x hx1 k hk =
      oddPhase6 n hn x hx1 :=
  stayListPrefix_append_stayListRev n hn hk _

theorem oddPhase6Suffix_succ (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    {k : ℕ} (hk : k + 1 ≤ luz x - 2) :
    oddPhase6Suffix n hn x hx1 (k + 1) hk =
      stayEdge (hn := hn) ⟨k, by
        have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩ ::
        oddPhase6Suffix n hn x hx1 k (by omega) := by
  rfl

theorem oddPhase7_def (n : ℕ) (hn : 1 ≤ n) (x : ℕ) :
    oddPhase7 n hn x = if luz x = 1 then [leaveEdge (hn := hn) ⟨0, hn⟩] else [] := by
  rfl

theorem oddCanonicalSwitches_def (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    oddCanonicalSwitches n hn x hx1 hodd =
      oddPhase1 n hn x hx1 ++ oddPhase2 n hn x hx1 hodd ++ oddPhase3 n hn x hx1 ++
        oddPhase4 n hn x hx1 ++ oddPhase5 n hn x hx1 hodd ++ oddPhase6 n hn x hx1 ++
        oddPhase7 n hn x := by
  rfl

theorem oddCanonicalSwitches_nonempty (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    oddCanonicalSwitches n hn x hx1 hodd ≠ [] := by
  rw [oddCanonicalSwitches_def, oddPhase3_def]
  simp

end CanonicalPhasesOdd

/-! ### Part 3: Intermediate Policy Characterizations and Lemma 12 -/

section IntermediatePolicies

/-- Policy after Phase 1 of Definition 11. -/
noncomputable def oddAfterPhase1 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n) :
    Policy (blandMDP n hn) :=
  applySwitchList (blandMDP n hn) (canonicalPolicy n hn x (by omega)) (oddPhase1 n hn x hx1)

/-- Policy after Phase 2 of Definition 11. -/
noncomputable def oddAfterPhase2 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : Policy (blandMDP n hn) :=
  applySwitchList (blandMDP n hn) (oddAfterPhase1 n hn x hx1) (oddPhase2 n hn x hx1 hodd)

/-- Policy after the first switch `enter(ℓ)` of Phase 3 of Definition 11. -/
noncomputable def oddAfterPhase3Enter (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : Policy (blandMDP n hn) :=
  (blandMDP n hn).applySwitch (oddAfterPhase2 n hn x hx1 hodd)
    (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)
    (Sum.inl (.b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩))
    (enter_mem_agentEdges _)

/-- Policy after Phase 3 of Definition 11. -/
noncomputable def oddAfterPhase3 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : Policy (blandMDP n hn) :=
  applySwitchList (blandMDP n hn) (oddAfterPhase2 n hn x hx1 hodd) (oddPhase3 n hn x hx1)

/-- Policy after `k ≤ luz x - 1` switches of Phase 4 of Definition 11. -/
noncomputable def oddAfterPhase4Prefix (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (k : ℕ) (hk : k ≤ luz x - 1) : Policy (blandMDP n hn) :=
  applySwitchList (blandMDP n hn) (oddAfterPhase3 n hn x hx1 hodd)
    (oddPhase4Prefix n hn x hx1 k hk)

/-- Policy after Phase 4 of Definition 11. -/
noncomputable def oddAfterPhase4 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : Policy (blandMDP n hn) :=
  oddAfterPhase4Prefix n hn x hx1 hodd (luz x - 1) le_rfl

/-- Policy after Phase 5 of Definition 11. -/
noncomputable def oddAfterPhase5 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : Policy (blandMDP n hn) :=
  applySwitchList (blandMDP n hn) (oddAfterPhase4 n hn x hx1 hodd) (oddPhase5 n hn x hx1 hodd)

/-- Policy after applying the prefix `stay(ℓ - 3), ..., stay(k)` (`k ≤ luz x - 2`) of Phase 6. -/
noncomputable def oddAfterPhase6Prefix (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (k : ℕ) (hk : k ≤ luz x - 2) : Policy (blandMDP n hn) :=
  applySwitchList (blandMDP n hn) (oddAfterPhase5 n hn x hx1 hodd)
    (oddPhase6Prefix n hn x hx1 k hk)

/-- Policy after Phase 6 of Definition 11. -/
noncomputable def oddAfterPhase6 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : Policy (blandMDP n hn) :=
  oddAfterPhase6Prefix n hn x hx1 hodd 0 (Nat.zero_le _)

/-- Policy after Phase 7 of Definition 11. -/
noncomputable def oddAfterPhase7 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) : Policy (blandMDP n hn) :=
  applySwitchList (blandMDP n hn) (oddAfterPhase6 n hn x hx1 hodd) (oddPhase7 n hn x)

theorem oddAfterPhase1_eq_applySwitch (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hb : bitOf x (luz x + 1) = true) :
    oddAfterPhase1 n hn x hx1 =
      (blandMDP n hn).applySwitch (canonicalPolicy n hn x (by omega))
        (.b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)
        (Sum.inl (aNext ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩))
        (leave_mem_agentEdges _) := by
  rw [oddAfterPhase1, oddPhase1_def]
  simp only [hb, ↓reduceIte, applySwitchList_cons, applySwitchList_nil]
  ext w; simp [leaveEdge_val]

theorem oddAfterPhase1_eq_canon (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hb : bitOf x (luz x + 1) = false) :
    oddAfterPhase1 n hn x hx1 = canonicalPolicy n hn x (by omega) := by
  rw [oddAfterPhase1, oddPhase1_def]
  simp only [hb, Bool.false_eq_true, ↓reduceIte, applySwitchList_nil]

theorem oddAfterPhase1_eq (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (w : BlandVertex n) :
    oddAfterPhase1 n hn x hx1 w =
      if bitOf x (luz x + 1) = true ∧
          w = .b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩ then
        Sum.inl (aNext ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)
      else canonicalPolicy n hn x (by omega) w := by
  by_cases hb : bitOf x (luz x + 1) = true
  · rw [oddAfterPhase1_eq_applySwitch n hn x hx1 hb, MDP.applySwitch_apply]
    simp [hb]
  · have hbf : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
    rw [oddAfterPhase1_eq_canon n hn x hx1 hbf]
    simp [hbf]

theorem oddAfterPhase2_eq_applySwitch (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (hc : bitOf x (luz x + 1) = true ∨ msb x < luz x) :
    oddAfterPhase2 n hn x hx1 hodd =
      (blandMDP n hn).applySwitch (oddAfterPhase1 n hn x hx1)
        (.b ⟨luz x - 1, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
          have := luz_pos_of_odd hodd; omega⟩)
        (Sum.inl (bNext ⟨luz x - 1, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
          have := luz_pos_of_odd hodd; omega⟩))
        (stay_mem_agentEdges _) := by
  rw [oddAfterPhase2, oddPhase2_def]
  simp only [hc, ↓reduceIte, applySwitchList_cons, applySwitchList_nil]
  ext w; simp [stayEdge_val]

theorem oddAfterPhase2_eq_phase1 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (hc : ¬ (bitOf x (luz x + 1) = true ∨ msb x < luz x)) :
    oddAfterPhase2 n hn x hx1 hodd = oddAfterPhase1 n hn x hx1 := by
  rw [oddAfterPhase2, oddPhase2_def]
  simp only [hc, ↓reduceIte, applySwitchList_nil]

theorem oddAfterPhase2_eq (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (w : BlandVertex n) :
    oddAfterPhase2 n hn x hx1 hodd w =
      if (bitOf x (luz x + 1) = true ∨ msb x < luz x) ∧
          w = .b ⟨luz x - 1, by
            have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
            have := luz_pos_of_odd hodd; omega⟩ then
        Sum.inl (bNext ⟨luz x - 1, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
          have := luz_pos_of_odd hodd; omega⟩)
      else oddAfterPhase1 n hn x hx1 w := by
  by_cases hc : bitOf x (luz x + 1) = true ∨ msb x < luz x
  · rw [oddAfterPhase2_eq_applySwitch n hn x hx1 hodd hc, MDP.applySwitch_apply]
    simp [hc]
  · rw [oddAfterPhase2_eq_phase1 n hn x hx1 hodd hc]
    simp [hc]

theorem oddAfterPhase2_b_pred (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    let hpos : 0 < luz x := luz_pos_of_odd hodd
    let hl : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
    oddAfterPhase2 n hn x hx1 hodd (.b ⟨luz x - 1, by omega⟩) =
      Sum.inl (bNext ⟨luz x - 1, by omega⟩) := by
  intro hpos hl
  by_cases hc : bitOf x (luz x + 1) = true ∨ msb x < luz x
  · rw [oddAfterPhase2_eq_applySwitch n hn x hx1 hodd hc, MDP.applySwitch_apply]
    simp
  · have hnot : ¬ (bitOf x (luz x + 1) = true) ∧ luz x ≤ msb x := by
      push Not at hc; exact hc
    have h1f : bitOf x (luz x + 1) = false := by cases h : bitOf x (luz x + 1) <;> simp_all
    have hlt_msb : luz x - 1 < msb x := by omega
    have hluz_f : bitOf x (luz x) = false := bitOf_luz x
    have hadd1 : luz x - 1 + 1 = luz x := by omega
    have hadd2 : luz x - 1 + 2 = luz x + 1 := by omega
    rw [oddAfterPhase2_eq_phase1 n hn x hx1 hodd hc, oddAfterPhase1_eq_canon n hn x hx1 h1f,
      canonicalPolicy_b]
    simp [hlt_msb, hadd1, hadd2, hluz_f, h1f]

theorem oddAfterPhase3Enter_eq_applySwitch (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    oddAfterPhase3Enter n hn x hx1 hodd =
      (blandMDP n hn).applySwitch (oddAfterPhase2 n hn x hx1 hodd)
        (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)
        (Sum.inl (.b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩))
        (enter_mem_agentEdges _) := by
  rfl

theorem oddAfterPhase3Enter_eq (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (w : BlandVertex n) :
    oddAfterPhase3Enter n hn x hx1 hodd w =
      if w = .a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩ then
        Sum.inl (.b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)
      else oddAfterPhase2 n hn x hx1 hodd w :=
  MDP.applySwitch_apply _ _ _ _ _ w

theorem oddAfterPhase3_eq_applySwitch (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    oddAfterPhase3 n hn x hx1 hodd =
      (blandMDP n hn).applySwitch (oddAfterPhase3Enter n hn x hx1 hodd) .t
        (Sum.inl (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩))
        (travel_mem_agentEdges _) := by
  rw [oddAfterPhase3, oddPhase3_def, applySwitchList_cons, applySwitchList_cons,
    applySwitchList_nil]
  ext w; simp [oddAfterPhase3Enter_eq, enterEdge_val, travelEdge_val]

theorem oddAfterPhase3_eq (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (w : BlandVertex n) :
    oddAfterPhase3 n hn x hx1 hodd w =
      if w = .t then Sum.inl (.a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)
      else if w = .a ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩ then
        Sum.inl (.b ⟨luz x, luz_lt_of_lt_two_pow_sub_one (by omega)⟩)
      else oddAfterPhase2 n hn x hx1 hodd w := by
  rw [oddAfterPhase3_eq_applySwitch, MDP.applySwitch_apply, oddAfterPhase3Enter_eq]

theorem oddAfterPhase4Prefix_zero (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    oddAfterPhase4Prefix n hn x hx1 hodd 0 (Nat.zero_le _) =
      oddAfterPhase3 n hn x hx1 hodd := by
  rw [oddAfterPhase4Prefix, oddPhase4Prefix_zero, applySwitchList_nil]

theorem oddAfterPhase4Prefix_eq (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {k : ℕ} (hk : k ≤ luz x - 1) (w : BlandVertex n) :
    oddAfterPhase4Prefix n hn x hx1 hodd k hk w =
      if ∃ j : Fin n, j.1 < k ∧ w = .a j then Sum.inl .t
      else oddAfterPhase3 n hn x hx1 hodd w := by
  rw [oddAfterPhase4Prefix, oddPhase4Prefix]
  split_ifs with h
  · obtain ⟨j, hj, rfl⟩ := h
    exact applySwitchList_boardList_lt _ _ hj
  · refine applySwitchList_boardList_of_ne _ _ fun j hj heq ↦ h ⟨j, hj, heq⟩

theorem oddAfterPhase4Prefix_succ (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {k : ℕ} (hk : k + 1 ≤ luz x - 1) :
    oddAfterPhase4Prefix n hn x hx1 hodd (k + 1) hk =
      (blandMDP n hn).applySwitch (oddAfterPhase4Prefix n hn x hx1 hodd k (by omega))
        (.a ⟨k, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩)
        (Sum.inl .t) (board_mem_agentEdges _) := by
  rw [oddAfterPhase4Prefix, oddPhase4Prefix_succ, applySwitchList_append, applySwitchList_cons,
    applySwitchList_nil]
  ext w; simp only [MDP.applySwitch_apply, boardEdge_val]; rfl

theorem oddAfterPhase4_eq_applySwitchList (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    oddAfterPhase4 n hn x hx1 hodd =
      applySwitchList (blandMDP n hn) (oddAfterPhase3 n hn x hx1 hodd)
        (oddPhase4 n hn x hx1) := by
  rfl

theorem oddAfterPhase4_eq (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (w : BlandVertex n) :
    oddAfterPhase4 n hn x hx1 hodd w =
      if ∃ j : Fin n, j.1 < luz x - 1 ∧ w = .a j then Sum.inl .t
      else oddAfterPhase3 n hn x hx1 hodd w :=
  oddAfterPhase4Prefix_eq n hn x hx1 hodd le_rfl w

theorem oddAfterPhase5_eq_applySwitch (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    oddAfterPhase5 n hn x hx1 hodd =
      (blandMDP n hn).applySwitch (oddAfterPhase4 n hn x hx1 hodd)
        (.a ⟨luz x - 1, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
          have := luz_pos_of_odd hodd; omega⟩)
        (Sum.inl (aNext ⟨luz x - 1, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
          have := luz_pos_of_odd hodd; omega⟩))
        (skip_mem_agentEdges _) := by
  rw [oddAfterPhase5, oddPhase5_def, applySwitchList_cons, applySwitchList_nil]
  ext w; simp [skipEdge_val]

theorem oddAfterPhase5_eq (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (w : BlandVertex n) :
    oddAfterPhase5 n hn x hx1 hodd w =
      if w = .a ⟨luz x - 1, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
          have := luz_pos_of_odd hodd; omega⟩ then
        Sum.inl (aNext ⟨luz x - 1, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega)
          have := luz_pos_of_odd hodd; omega⟩)
      else oddAfterPhase4 n hn x hx1 hodd w := by
  rw [oddAfterPhase5_eq_applySwitch, MDP.applySwitch_apply]

theorem oddAfterPhase6Prefix_self (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    oddAfterPhase6Prefix n hn x hx1 hodd (luz x - 2) le_rfl =
      oddAfterPhase5 n hn x hx1 hodd := by
  rw [oddAfterPhase6Prefix, oddPhase6Prefix_self, applySwitchList_nil]

theorem oddAfterPhase6Prefix_step (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {k : ℕ} (hk : k < luz x - 2) :
    oddAfterPhase6Prefix n hn x hx1 hodd k (by omega) =
      (blandMDP n hn).applySwitch
        (oddAfterPhase6Prefix n hn x hx1 hodd (k + 1) hk)
        (.b ⟨k, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩)
        (Sum.inl (bNext ⟨k, by
          have := luz_lt_of_lt_two_pow_sub_one (show x < 2 ^ n - 1 by omega); omega⟩))
        (stay_mem_agentEdges _) := by
  rw [oddAfterPhase6Prefix, oddPhase6Prefix_step n hn x hx1 hk, applySwitchList_append,
    applySwitchList_cons, applySwitchList_nil]
  ext w; simp only [MDP.applySwitch_apply, stayEdge_val]; rfl

theorem oddAfterPhase6Prefix_eq (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) {k : ℕ} (hk : k ≤ luz x - 2) (w : BlandVertex n) :
    oddAfterPhase6Prefix n hn x hx1 hodd k hk w =
      match w with
      | .b j =>
        if k ≤ j.1 ∧ j.1 < luz x - 2 then Sum.inl (bNext j)
        else oddAfterPhase5 n hn x hx1 hodd (.b j)
      | _ => oddAfterPhase5 n hn x hx1 hodd w := by
  rw [oddAfterPhase6Prefix, oddPhase6Prefix]
  cases w with
  | b j =>
    dsimp only
    split_ifs with h
    · exact applySwitchList_stayListPrefix_ge_lt _ _ _ h.1 h.2
    · refine applySwitchList_stayListPrefix_of_ne _ _ _ fun r hr1 hr2 heq ↦ ?_
      obtain rfl := BlandVertex.b.inj heq
      exact h ⟨hr1, hr2⟩
  | t | a _ | d | s =>
    exact applySwitchList_stayListPrefix_of_ne _ _ _ fun r _ _ heq ↦ by cases heq

theorem oddAfterPhase6_eq_applySwitchList (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    oddAfterPhase6 n hn x hx1 hodd =
      applySwitchList (blandMDP n hn) (oddAfterPhase5 n hn x hx1 hodd)
        (oddPhase6 n hn x hx1) := by
  rw [oddAfterPhase6, oddAfterPhase6Prefix, oddPhase6Prefix_zero]

theorem oddAfterPhase6_eq (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (w : BlandVertex n) :
    oddAfterPhase6 n hn x hx1 hodd w =
      match w with
      | .b j =>
        if j.1 < luz x - 2 then Sum.inl (bNext j)
        else oddAfterPhase5 n hn x hx1 hodd (.b j)
      | _ => oddAfterPhase5 n hn x hx1 hodd w := by
  rw [oddAfterPhase6, oddAfterPhase6Prefix_eq]
  cases w <;> simp

theorem oddAfterPhase6_b (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (j : Fin n) :
    oddAfterPhase6 n hn x hx1 hodd (.b j) =
      if j.1 < luz x - 2 then Sum.inl (bNext j)
      else oddAfterPhase5 n hn x hx1 hodd (.b j) := by
  rw [oddAfterPhase6_eq]

theorem oddAfterPhase7_eq_applySwitch (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (hl1 : luz x = 1) :
    oddAfterPhase7 n hn x hx1 hodd =
      (blandMDP n hn).applySwitch (oddAfterPhase6 n hn x hx1 hodd) (.b ⟨0, hn⟩)
        (Sum.inl (aNext ⟨0, hn⟩)) (leave_mem_agentEdges ⟨0, hn⟩) := by
  rw [oddAfterPhase7, oddPhase7_def]
  simp only [hl1, ↓reduceIte, applySwitchList_cons, applySwitchList_nil]
  ext w; simp [leaveEdge_val]

theorem oddAfterPhase7_eq_phase6 (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (hl1 : luz x ≠ 1) :
    oddAfterPhase7 n hn x hx1 hodd = oddAfterPhase6 n hn x hx1 hodd := by
  rw [oddAfterPhase7, oddPhase7_def]
  simp only [hl1, ↓reduceIte, applySwitchList_nil]

theorem oddAfterPhase7_eq (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) (w : BlandVertex n) :
    oddAfterPhase7 n hn x hx1 hodd w =
      if luz x = 1 ∧ w = .b ⟨0, hn⟩ then Sum.inl (aNext ⟨0, hn⟩)
      else oddAfterPhase6 n hn x hx1 hodd w := by
  by_cases hl1 : luz x = 1
  · rw [oddAfterPhase7_eq_applySwitch n hn x hx1 hodd hl1, MDP.applySwitch_apply]
    simp [hl1]
  · rw [oddAfterPhase7_eq_phase6 n hn x hx1 hodd hl1]
    simp [hl1]

/-- Applying `oddCanonicalSwitches` to `π_x` equals `oddAfterPhase7`. -/
theorem applySwitchList_oddCanonicalSwitches (n : ℕ) (hn : 1 ≤ n) (x : ℕ) (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    applySwitchList (blandMDP n hn) (canonicalPolicy n hn x (by omega))
        (oddCanonicalSwitches n hn x hx1 hodd) =
      oddAfterPhase7 n hn x hx1 hodd := by
  rw [oddCanonicalSwitches_def]
  simp only [applySwitchList_append]
  change applySwitchList (blandMDP n hn)
    (applySwitchList (blandMDP n hn) (oddAfterPhase5 n hn x hx1 hodd) (oddPhase6 n hn x hx1))
    (oddPhase7 n hn x) = _
  rw [← oddAfterPhase6_eq_applySwitchList]
  rfl

/-- **Lemma 12 (`\label{odd phases result in next canonical}`, `main_arXiv.tex:869-950`)**:
applying `oddCanonicalSwitches` to `π_x` (`x` odd, `x + 1 < 2 ^ n`) produces `π_{x+1}`. -/
theorem oddPhases_result_in_next_canonical (n : ℕ) (hn : 1 ≤ n) {x : ℕ} (hx1 : x + 1 < 2 ^ n)
    (hodd : x % 2 = 1) :
    applySwitchList (blandMDP n hn) (canonicalPolicy n hn x (by omega))
        (oddCanonicalSwitches n hn x hx1 hodd) =
      canonicalPolicy n hn (x + 1) hx1 := by
  rw [applySwitchList_oddCanonicalSwitches]
  have hx : x < 2 ^ n := by omega
  have hx0 : 0 < x := by omega
  have hlpos : 0 < luz x := luz_pos_of_odd hodd
  have hln : luz x < n := luz_lt_of_lt_two_pow_sub_one (by omega)
  have hlsb : lsb (x + 1) = luz x := lsb_add_one_eq_luz x
  have hluz_msb_x1 : luz x ≤ msb (x + 1) := le_msb_of_bitOf (bitOf_add_one_luz x)
  have hmsb_gt : ∀ j : ℕ, luz x < j → (msb (x + 1) ≤ j ↔ msb x ≤ j) := by
    intro j hj
    rcases msb_lt_luz_or_luz_lt_msb hx0 with hlt | hlt
    · have hEq := (luz_eq_msb_add_one_of_msb_lt hx0 hlt).2
      rw [hEq]
      constructor <;> intro <;> omega
    · rw [msb_add_one_of_luz_lt hlt]
  have hlt_msb_gt : ∀ j : ℕ, luz x < j → (j < msb (x + 1) ↔ j < msb x) := by
    intro j hj
    have := hmsb_gt j hj
    omega
  ext w
  cases w with
  | s =>
    simp [oddAfterPhase7_eq, oddAfterPhase6_eq, oddAfterPhase5_eq, oddAfterPhase4_eq,
      oddAfterPhase3_eq, oddAfterPhase2_eq, oddAfterPhase1_eq]
  | d =>
    simp [oddAfterPhase7_eq, oddAfterPhase6_eq, oddAfterPhase5_eq, oddAfterPhase4_eq,
      oddAfterPhase3_eq, oddAfterPhase2_eq, oddAfterPhase1_eq]
  | t =>
    simp [oddAfterPhase7_eq, oddAfterPhase6_eq, oddAfterPhase5_eq, oddAfterPhase4_eq,
      oddAfterPhase3_eq, hlsb]
  | a i =>
    rw [oddAfterPhase7_eq]
    simp only [reduceCtorEq, and_false, ↓reduceIte, oddAfterPhase6_eq, oddAfterPhase5_eq]
    by_cases hil : i.1 < luz x - 1
    · have hne1 : BlandVertex.a i ≠ .a ⟨luz x - 1, by omega⟩ := by
        simp [Fin.ext_iff]; omega
      have hex : ∃ j : Fin n, j.1 < luz x - 1 ∧ BlandVertex.a i = .a j := ⟨i, hil, rfl⟩
      simp only [hne1, ↓reduceIte, oddAfterPhase4_eq, hex, canonicalPolicy_a]
      have hf1 : bitOf (x + 1) i.1 = false := bitOf_add_one_of_lt_luz (by omega)
      have hf2 : bitOf (x + 1) (i.1 + 1) = false := bitOf_add_one_of_lt_luz (by omega)
      have hnot : ¬ msb (x + 1) ≤ i.1 := by omega
      simp [hf1, hf2, hnot]
    · by_cases hip : i.1 = luz x - 1
      · obtain rfl : i = ⟨luz x - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hln⟩ := Fin.ext hip
        simp only [↓reduceIte, canonicalPolicy_a]
        have hf1 : bitOf (x + 1) (luz x - 1) = false := bitOf_add_one_of_lt_luz (by omega)
        have ht2 : bitOf (x + 1) (luz x - 1 + 1) = true := by
          rw [show luz x - 1 + 1 = luz x by omega]
          exact bitOf_add_one_luz x
        simp [hf1, ht2]
      · have hne1 : BlandVertex.a i ≠ .a ⟨luz x - 1, by omega⟩ := by
          simp [Fin.ext_iff, hip]
        have hnex : ¬ ∃ j : Fin n, j.1 < luz x - 1 ∧ BlandVertex.a i = .a j := by
          rintro ⟨j, hj1, hj2⟩
          obtain rfl := BlandVertex.a.inj hj2
          exact hil hj1
        simp only [hne1, ↓reduceIte, oddAfterPhase4_eq, hnex, oddAfterPhase3_eq, reduceCtorEq]
        by_cases hil0 : i.1 = luz x
        · obtain rfl : i = ⟨luz x, hln⟩ := Fin.ext hil0
          simp only [↓reduceIte, canonicalPolicy_a]
          have ht : bitOf (x + 1) (luz x) = true := bitOf_add_one_luz x
          simp [ht]
        · have hgt : luz x < i.1 := by omega
          have hne2 : BlandVertex.a i ≠ .a ⟨luz x, hln⟩ := by
            simp [Fin.ext_iff, hil0]
          simp only [hne2, ↓reduceIte, oddAfterPhase2_eq, reduceCtorEq, and_false,
            oddAfterPhase1_eq, canonicalPolicy_a]
          have hb1 : bitOf (x + 1) i.1 = bitOf x i.1 := bitOf_add_one_of_luz_lt hgt
          have hb2 : bitOf (x + 1) (i.1 + 1) = bitOf x (i.1 + 1) :=
            bitOf_add_one_of_luz_lt (by omega)
          simp [hb1, hb2, hmsb_gt i.1 hgt]
  | b i =>
    by_cases hgt : luz x < i.1
    · have hne7 : ¬ (luz x = 1 ∧ BlandVertex.b i = .b ⟨0, hn⟩) := by
        rintro ⟨_, hb0⟩
        have := congrArg Fin.val (BlandVertex.b.inj hb0)
        dsimp at this; omega
      have hne2 : ¬ ((bitOf x (luz x + 1) = true ∨ msb x < luz x) ∧
          BlandVertex.b i = .b ⟨luz x - 1, by omega⟩) := by
        rintro ⟨_, hb2⟩
        have := congrArg Fin.val (BlandVertex.b.inj hb2)
        dsimp at this; omega
      have hne1 : ¬ (bitOf x (luz x + 1) = true ∧ BlandVertex.b i = .b ⟨luz x, hln⟩) := by
        rintro ⟨_, hb1⟩
        have := congrArg Fin.val (BlandVertex.b.inj hb1)
        dsimp at this; omega
      have hnot6 : ¬ i.1 < luz x - 2 := by omega
      simp only [oddAfterPhase7_eq, hne7, ↓reduceIte, oddAfterPhase6_b, hnot6,
        oddAfterPhase5_eq, reduceCtorEq, oddAfterPhase4_eq, oddAfterPhase3_eq,
        oddAfterPhase2_eq, hne2, oddAfterPhase1_eq, hne1, canonicalPolicy_b]
      have hb0 : bitOf (x + 1) i.1 = bitOf x i.1 := bitOf_add_one_of_luz_lt hgt
      have hb1 : bitOf (x + 1) (i.1 + 1) = bitOf x (i.1 + 1) :=
        bitOf_add_one_of_luz_lt (by omega)
      have hb2 : bitOf (x + 1) (i.1 + 2) = bitOf x (i.1 + 2) :=
        bitOf_add_one_of_luz_lt (by omega)
      simp [hb0, hb1, hb2, hlt_msb_gt i.1 hgt]
    · by_cases hil : i.1 = luz x
      · obtain rfl : i = ⟨luz x, hln⟩ := Fin.ext hil
        have hne7 : ¬ (luz x = 1 ∧ (BlandVertex.b ⟨luz x, hln⟩ : BlandVertex n) = .b ⟨0, hn⟩) := by
          rintro ⟨hl1, hb0⟩
          have := congrArg Fin.val (BlandVertex.b.inj hb0)
          dsimp at this; omega
        have hne2 : ¬ ((bitOf x (luz x + 1) = true ∨ msb x < luz x) ∧
            (BlandVertex.b ⟨luz x, hln⟩ : BlandVertex n) = .b ⟨luz x - 1, by omega⟩) := by
          rintro ⟨_, hb2⟩
          have := congrArg Fin.val (BlandVertex.b.inj hb2)
          dsimp at this; omega
        have hnot6 : ¬ (⟨luz x, hln⟩ : Fin n).1 < luz x - 2 := by dsimp; omega
        simp only [oddAfterPhase7_eq, hne7, ↓reduceIte, oddAfterPhase6_b, hnot6,
          oddAfterPhase5_eq, reduceCtorEq, oddAfterPhase4_eq, oddAfterPhase3_eq,
          oddAfterPhase2_eq, hne2]
        by_cases hxp1 : bitOf x (luz x + 1) = true
        · have heq1 : bitOf x (luz x + 1) = true ∧
              (BlandVertex.b ⟨luz x, hln⟩ : BlandVertex n) = .b ⟨luz x, hln⟩ := ⟨hxp1, rfl⟩
          rw [oddAfterPhase1_eq]
          simp only [heq1, canonicalPolicy_b]
          have hxt : bitOf (x + 1) (luz x) = true := bitOf_add_one_luz x
          have hx1t : bitOf (x + 1) (luz x + 1) = true := by
            rw [bitOf_add_one_of_luz_lt (Nat.lt_succ_self _)]; exact hxp1
          simp [hxt, hx1t]
        · have hf1 : bitOf x (luz x + 1) = false := by
            cases h : bitOf x (luz x + 1) <;> simp_all
          simp only [oddAfterPhase1_eq, hf1, Bool.false_eq_true, false_and, ↓reduceIte,
            canonicalPolicy_b]
          have hbf_x1 : bitOf (x + 1) (luz x + 1) = false := by
            rw [bitOf_add_one_of_luz_lt (Nat.lt_succ_self _)]; exact hf1
          have hbf2 : bitOf (x + 1) (luz x + 2) = bitOf x (luz x + 2) :=
            bitOf_add_one_of_luz_lt (by omega)
          have hmsb_eq : luz x < msb (x + 1) ↔ luz x < msb x := by
            rcases msb_lt_luz_or_luz_lt_msb hx0 with hlt | hlt
            · rw [(luz_eq_msb_add_one_of_msb_lt hx0 hlt).2]
              constructor <;> intro <;> omega
            · rw [msb_add_one_of_luz_lt hlt]
          simp [hbf_x1, hbf2, hmsb_eq]
      · by_cases hip : i.1 = luz x - 1
        · by_cases hl1 : luz x = 1
          · obtain rfl : i = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
            have heq7 : luz x = 1 ∧ (BlandVertex.b ⟨0, hn⟩ : BlandVertex n) = .b ⟨0, hn⟩ :=
              ⟨hl1, rfl⟩
            rw [oddAfterPhase7_eq]
            simp only [heq7]
            rw [canonicalPolicy_b]
            have hxt : bitOf (x + 1) 1 = true := hl1 ▸ bitOf_add_one_luz x
            simp [hxt]
          · obtain rfl : i = ⟨luz x - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hln⟩ := Fin.ext hip
            have hne7 : ¬ (luz x = 1 ∧
                (BlandVertex.b ⟨luz x - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hln⟩ :
                  BlandVertex n) = .b ⟨0, hn⟩) :=
              fun h ↦ hl1 h.1
            have hnot6 : ¬ (⟨luz x - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hln⟩ : Fin n).1 <
                luz x - 2 := by
              dsimp; omega
            simp only [oddAfterPhase7_eq, hne7, ↓reduceIte, oddAfterPhase6_b, hnot6,
              oddAfterPhase5_eq, reduceCtorEq, oddAfterPhase4_eq, oddAfterPhase3_eq]
            rw [oddAfterPhase2_b_pred n hn x hx1 hodd, canonicalPolicy_b]
            have hb_lt : luz x - 1 < msb (x + 1) := by omega
            have hb_pos : 0 < luz x - 1 := by omega
            have hbi : bitOf (x + 1) (luz x - 1) = false := bitOf_add_one_of_lt_luz (by omega)
            have hbi1 : bitOf (x + 1) (luz x - 1 + 1) = true := by
              rw [show luz x - 1 + 1 = luz x by omega]; exact bitOf_add_one_luz x
            simp [hb_lt, hb_pos, hbi, hbi1]
        · by_cases hi2 : i.1 = luz x - 2
          · have hl2 : 2 ≤ luz x := by omega
            have hne7 : ¬ (luz x = 1 ∧ BlandVertex.b i = .b ⟨0, hn⟩) := fun h ↦ by omega
            have hne2 : ¬ ((bitOf x (luz x + 1) = true ∨ msb x < luz x) ∧
                BlandVertex.b i = .b ⟨luz x - 1, by omega⟩) := by
              rintro ⟨_, hb2⟩
              have := congrArg Fin.val (BlandVertex.b.inj hb2)
              dsimp at this; omega
            have hne1 : ¬ (bitOf x (luz x + 1) = true ∧ BlandVertex.b i = .b ⟨luz x, hln⟩) := by
              rintro ⟨_, hb1⟩
              have := congrArg Fin.val (BlandVertex.b.inj hb1)
              dsimp at this; omega
            have hnot6 : ¬ i.1 < luz x - 2 := by omega
            simp only [oddAfterPhase7_eq, hne7, ↓reduceIte, oddAfterPhase6_b, hnot6,
              oddAfterPhase5_eq, reduceCtorEq, oddAfterPhase4_eq, oddAfterPhase3_eq,
              oddAfterPhase2_eq, hne2, oddAfterPhase1_eq, hne1, canonicalPolicy_b]
            have hx_i : bitOf x i.1 = true := bitOf_of_lt_luz (by omega)
            have hx_i1 : bitOf x (i.1 + 1) = true := bitOf_of_lt_luz (by omega)
            have hx1_i1 : bitOf (x + 1) (i.1 + 1) = false := bitOf_add_one_of_lt_luz (by omega)
            have hx1_i2 : bitOf (x + 1) (i.1 + 2) = true := by
              rw [show i.1 + 2 = luz x by omega]; exact bitOf_add_one_luz x
            simp [hx_i, hx_i1, hx1_i1, hx1_i2]
          · have hilt : i.1 < luz x - 2 := by omega
            have hl3 : 3 ≤ luz x := by omega
            have hne7 : ¬ (luz x = 1 ∧ BlandVertex.b i = .b ⟨0, hn⟩) := fun h ↦ by omega
            simp only [oddAfterPhase7_eq, hne7, ↓reduceIte, oddAfterPhase6_b, hilt,
              canonicalPolicy_b]
            have hlt_m : i.1 < msb (x + 1) := by omega
            have hf1 : bitOf (x + 1) (i.1 + 1) = false := bitOf_add_one_of_lt_luz (by omega)
            have hf2 : bitOf (x + 1) (i.1 + 2) = false := bitOf_add_one_of_lt_luz (by omega)
            simp [hlt_m, hf1, hf2]

end IntermediatePolicies

end Papers.arxiv_2309_14034
