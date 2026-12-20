module

public import Tessella.Proofs.Core.GilbreathCriterion

/-!
# A witness for the criterion with entries up to 4

The hypotheses of {lit}`deterministic_criterion_uniform` hold with {lit}`M = 2`,
{lit}`L = K = 24` and {lit}`N = 20597` for a sequence {lit}`witness3` with entries in
{lit}`{0, …, 4}` (109 threes and 47 fours among the first {lit}`N`). An entry at least 2
survives to row 31 of its triangle, and the bottom entry is even, so parity alone leaves 0, 2
and 4 open there: the conclusion is not automatic.

The sequence was found by {lit}`workloads/gilbreath/witness/search4.c`. Its
entries are stored in three bit planes: bit {lit}`j` of {lit}`w3P0` is the parity of entry
{lit}`j`, bit {lit}`j` of {lit}`w3P1` marks the values 2 and 3, and bit {lit}`j` of {lit}`w3P2`
marks the value 4.
-/

@[expose] public section

namespace Tessella.Proofs.GilbreathTowers

open Tessella.Exact.Gilbreath Tessella.Proofs.Gilbreath

/-- Parity plane of {lit}`witness3`. -/
def w3P0 : ℕ := 0x1a17dd4ed01c4676c07e9dbead99f811d2abdb6907b6e3abd2d36c04b43ea76b1bfa889e24a0844e8c35fd73af5c9ca3c02baf98f8d25f60dedccff27bb8207fbc34a171b674f8297dbb776ce283d45ec58d3e8c3296336ecc6feec92998b816c996e8284937cfa60b7aee0f460bf63f353b656c6bf6aba5a4db417c7685b048b044c3d50ecbaeaadb83432e124f6566cc6cca1c0cd0cc343112539d521ab275f7f939cf78fe447088a01bdfeafa8f82a0633c802e410c8967c61e9162e9b45502976d0bcdef5053c7aa3de44eab719f2e04bd53d7ffeea655f1b09ec1ef9d29672257732338e8f06c74897e4a489370c60677041c9e5e1ff4a750387384caa13889c21a0bb70b26853be49ec2bac70c53476a2accf716d37f580435a376e0f340ea5c33f345750b1eccf41d73d0128e06859372d63e2afa6aa4baa2f456f68fb41b9818db8b5a8366f455c673ce2dcd691b3e4a878718b53c69fb3f8c6b4d1ff5aed55aecaf97374cecd30f607200052e762227e5987501109f88e6010dc30bb869448a90acb7859abbcda9c9dce512e15eb3a2ab3c4d1aea04367f97074e4f471c706e22325f1005c2ecf663d1343e4b22136a595527f55c613796ba4ef7255d50086338bae867e5c69264e379fd061000ae06b92af071cb118a5c1fc5d3f8bdf6ad86bb862a6091a9ca9e35a807e048264fcfc352ef8a5e802fa5cffbc2ce906b5471be3c72f47fd28c16e96589171931512df463b135b2fc94a90279c9cfeeec4219cfaec664c27c6445a878a56cd6f3fb874e4c5fc3911cb425d92bf2119101d62d6f5cd349ddaa824a49a34fc0fdc2a929aa9cd7a683d7f1e60be892940ea5a9ae8f1b2b29cc4c122ae1bd1c9380f3a3c9f85013e5c82b3937fa9bb2431a7ae22d497368801c49d66e5b88ac96843f277aa2455e0dd5179e7961ce4cd65ea36cafd855c610c9cfaab4c7d7c8fdec8e8a2d40d27140d58f1795dfe0ced3abc1c24be67929121fb2e64d166bf91efaf2052f5a63cb0476b761bf0f3bca8323198afe5a3623f8d3164c01dd103f12a2e9290364e619478e3ee94cec2080ba025828b1dae6e9ea7ba2be4ae4deeefcf951da56fd0c2c60093be1d770cefd6906eee02ac9b6eda68296b409b5fbf20c1b0ed05c806ca0ca30905400f6f3d158735e9e3f09877be334b16b925de29135535bc16d4c2680b714bf31eb3da93dd14119717b97c14d5cc6af5c4a127be33b8840bf8573ae826c6765fb51805cd31cd4e4fd4a2ce488b78d20ae765687f6f2b263eacf3ad2d645153b4e6a66e08ed9cfad07c6ca18e3894760910226962d5913722d0c7696f619497030410f0700fe3bbaa5c6307b366b6f9b6cabaf274f2ea305b946d24e512e877fdcf024c8b32aa6d4d9022e521e902abc6983063c586e2d163d3f667638c95445be3c621caffc883713623c40b089e44a55d2f17f013eb59867f34f609b8bdc2c5d4a4ed25d972d44d6cde3333aa994cab63a514934e353407621fa7dbc90526cf7ceee5e81447dd27f03d313f86c69e5a5618b64f0c6cc88666aa8ec7da3c690d7d1fcf61c0cdb3d54157b64f90ee04e89c7d41940d7475523d69090181e7bb21125a9a2117ecf9ae9e81bfc69613c174e07852fd3475611a7ab7edb7cf83737abbaedbf4bf599676086626e7f9e5d2c14c752a637654672c4947540409c98dd9131abc84b56b688adf2a97ce3f24be2ad6018909f6a7dece14d0f8ed775f070a0c9e652c566e2eeded019e7781b769a0128f2688455ad12cafc93c7701fee49638e7dff09b59df9d863af170ccc4a34872d229813857f0b6f1086e52b0edad95d2479676a7cb2d351cf68e9f64615aa6831733fac106deadc5f2e8865119ac547e24148f8cc281e324faad767fbae5556a90089b535bbb5c9284c00fe5f7d25bec9b8fdf9ec426a0d2f571a4fdb0c34792e66397167428d10becf102e76f0f9a0a74e89f7d3fdf19c7ec67bef2c36d11bf0be3cd4aa0e62186762c9bf36a426e3bb0560cebe56df11bbca2269303ff28e5054f38179b08cf074087bc3bbeb064b03a46904483da4ae19e3215c6fb1fa9b6e2a1c188d8b60c439dfef10f240906164a12ce048820391e4150f7d41a12f6ffb65b2f0bf09a6b3978adf7858fc8a575d8ed231039993877e22eaecc4def96c00cb619ff0f1f96fec1347827c1fb3fac56a82c904e50a028e2b9df59d47317e0619e90062db290d85b033cf12450110d10ef486de520755b636a3b200ae0bbd0a34cbf23205329c8f4e3a915a7e8efc3641318acb5079085dac0f334a3d15a58dd06c6c48c1280f52ba5b2cc41e011ccd0730072418aec1af2df551db0ab36083b5b4ee972a244e23b4ff9d1106e08a4a5912407a8aec427bfc0cf13ef4f31c885d8e7bdf178f4c2e662a88b24c4ad02a0d22e0b501e2fc0fb08ed1f91238551578e00926075dc010272c22e0aa134c57cfe13ba32aa22f8cb401281eec4a3df54fe170ed6305d99dc466774a8050fafc56755ed80b23270b081d07061bc17bf5193e0a521f54eeb1f4292e30c2c3cd6e338b5e27904bf7ee652ebe585ee3b17127a20ce7484bc8003b7db2269ec93a5cf090d2aacd1fb11f4e624bf26ababbdc892c4ec5f100321b91501fed6a79d68204aab19f110f1813bcb479d0718dccefec7b326f8bf472f7c326276855b3bfa3f43c6d0f3a0f94f19bc5bdb075697849c97d06dbfd890cdb9fd2ba7ea5451846c21fe800af9b377b547eba25f26115f2a46d9cb70ff5d23264535fb783212a6c2ed47ea855e1cc47b8c90670be71b391d66ceb5a72e4e4a311ba8e5351ca9bf7ad6263d168ea2f9e48a32d54056cc1e34230a9f9550661187ea768238732f2c31888f16e904aeeb04639fb1b5aedc92fffc0e20dc56fa1e6565996e6208c6d589119c06fc2073211f2b5f40801843d65720799ba97576112df652a84f2adf42cd875acda1f06a1502a3ea9cfb53b794cd6e59b2e616c01eb40ec8ed15d3698158757bcdb3423ce706f2c3a44e34af5329de61039fd590970726d3679ba68ba5e7a612cbbd38c5bc166bcf45d2db0d00ac791c800b748502e2224e31a579f395c4c3ba38ceae533e10c64b099a0020c5fc6ceeb25863b26d6ce7fc38b645417fe0d2558f79c767b255690dc68ae9c46df79516e8f397b88f2b15b18c6a41ea20e1bdc89f4e6186da0979451946b8ce8d2e40c7f9bcb10e1129b8e9377a53782d8b064fcbd4f9ba3dc22d9c2fbc38cdbb6e14c50e2ad69380eb3cb1a50925893269f85ae32c26cc1ffe66325b2705cebd09c6c75ac600e6cd04e6f02c6244c0fd77393488def9fe0d1d3033a46afc58acd587dbc26684287b1ec7490cf60807bfbf71abc6ecbc55f44a32f5ea4f955319934aff3a88690381e3dacdb164d22477532faab2444653fd6051316cee46b7bd48fd6369ea9f69bc10ca4cd21219c4219ef082da49a1fbd3a8c06b52cf36729b6e958f6a978aad8cffb7df507bc898783d277f95d60c97b1dc33c1008575b6ad5249aa998d7f7ce86774f43ae0b634c14b75398a9097a7c64d909afb6cb76be31ca372475c68a7064bdcbf8d4007bd7d1f6804fc66c5c8f8140f480522530ba6e49185a

/-- Bit {lit}`j` set: entry {lit}`j` is 2 or 3. -/
def w3P1 : ℕ := 0x80bacd64121bf3a4638c179b6538384dbf1475c69a96158d737984507893cc3016138f3543ae6164f0f46a84751900cd8140

/-- Bit {lit}`j` set: entry {lit}`j` is 4. -/
def w3P2 : ℕ := 0x40002828080000200100000800140100080000000088a0000040280000000090180200200100612030305028a0001204224

/-- A sequence with entries in {lit}`{0, …, 4}` meeting the criterion's hypotheses with
{lit}`M = 2`. -/
def witness3 (j : ℕ) : ℕ :=
  if w3P0.testBit j then (if w3P1.testBit j then 3 else 1)
  else if w3P2.testBit j then 4 else if w3P1.testBit j then 2 else 0

theorem witness3_le (j : ℕ) : witness3 j ≤ 4 := by
  unfold witness3; split_ifs <;> norm_num

theorem witness3_two : witness3 2 = 4 ∧ witness3 6 = 3 := by decide +kernel

/-! ## Parity: every window of 24 holds an odd entry, in every row -/

theorem witness3_bitsOk : bitsOk 24 w3P0 20597 20597 = true := by decide +kernel

theorem witness3_parity (j : ℕ) : w3P0.testBit j = decide (witness3 j % 2 = 1) := by
  unfold witness3
  by_cases h0 : w3P0.testBit j <;> by_cases h1 : w3P1.testBit j <;>
    by_cases h2 : w3P2.testBit j <;> simp [h0, h1, h2]

theorem witness3_odd (i j : ℕ) (hij : j + i + 24 ≤ 20597) :
    ∃ h < 24, val witness3 i (j + h) % 2 = 1 := by
  set p : ℕ → ℕ := fun n => witness3 n % 2
  have hp : ∀ j, p j ≤ 1 := fun j => by simp only [p]; omega
  obtain ⟨h, hh, hne⟩ := bitsOk_sound p hp 24 (by norm_num) 20597 0 w3P0 20597
    witness3_bitsOk (fun j _ => by rw [witness3_parity]; rfl) i (by omega) j (by omega)
  refine ⟨h, hh, ?_⟩
  rw [val_mod_two]
  change val p i (j + h) = 1
  have := val_le hp i (j + h)
  rw [Nat.zero_add] at hne
  omega

/-- The bottom entry of {lit}`witness3`'s triangle is even, so it is 0, 2 or 4; parity does not
decide between them. -/
theorem witness3_bottom_even : val witness3 20596 0 % 2 = 0 := by
  set p : ℕ → ℕ := fun n => witness3 n % 2
  have hp : ∀ j, p j ≤ 1 := fun j => by simp only [p]; omega
  have h := xorRows_testBit p hp 20596 0 w3P0 20597
    (fun j _ => by rw [witness3_parity]; rfl) 0 (by norm_num)
  have hb : (xorRows w3P0 20597 20596).testBit 0 = false := by decide +kernel
  rw [hb, Nat.zero_add] at h
  rw [val_mod_two]
  change val p 20596 0 = 0
  have := val_le hp 20596 0
  have hne : val p 20596 0 ≠ 1 := decide_eq_false_iff_not.mp h.symm
  omega

/-! ## The top rows, where entries above 1 occur

Rows 0 to 31 are computed as lists. In each, every window of 24 holds an entry that is neither
0 nor 3, and every entry of row 32 is at most 1. -/

/-- Bit {lit}`j` is set when entry {lit}`j` of the list is neither 0 nor 3. -/
def maskOf : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 * maskOf xs + (if x ≠ 0 ∧ x ≠ 3 then 1 else 0)

theorem testBit_maskOf : ∀ (l : List ℕ) (j : ℕ),
    (maskOf l).testBit j = true ↔ ∃ x, l[j]? = some x ∧ x ≠ 0 ∧ x ≠ 3
  | [], j => by simp [maskOf]
  | x :: xs, 0 => by
      simp only [maskOf, Nat.testBit_zero, List.getElem?_cons_zero, Option.some.injEq,
        exists_eq_left', decide_eq_true_eq]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => by omega⟩
      · exact ⟨fun hh => absurd hh (by omega), fun hh => absurd hh h⟩
  | x :: xs, j + 1 => by
      rw [maskOf, Nat.testBit_succ,
        show (2 * maskOf xs + (if x ≠ 0 ∧ x ≠ 3 then 1 else 0)) / 2 = maskOf xs by
          split_ifs <;> omega,
        testBit_maskOf xs j]
      simp

/-- Check rows {lit}`0, …, t - 1` for windows of {lit}`K` valued in {lit}`{0, 3}`, then that row
{lit}`t` has no entry above 1. -/
def topOk (K : ℕ) : List ℕ → ℕ → Bool
  | r, 0 => r.all (· ≤ 1)
  | r, t + 1 =>
    (r.length < K ||
      (orShifts (maskOf r) K) % 2 ^ (r.length + 1 - K) == 2 ^ (r.length + 1 - K) - 1) &&
      topOk K (diffRow r) t

theorem row_succ' (l : List ℕ) (s : ℕ) : row l (s + 1) = row (diffRow l) s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [row, ih]; rfl

theorem topOk_sound (K : ℕ) :
    ∀ t (r : List ℕ), topOk K r t = true →
      (∀ s < t, ∀ j, j + K ≤ (row r s).length →
        ∃ h < K, ∃ x, (row r s)[j + h]? = some x ∧ x ≠ 0 ∧ x ≠ 3) ∧
      (∀ x ∈ row r t, x ≤ 1) := by
  intro t
  induction t with
  | zero =>
    intro r hr
    simp only [topOk, List.all_eq_true, decide_eq_true_eq] at hr
    exact ⟨fun s hs => absurd hs (Nat.not_lt_zero s), hr⟩
  | succ t ih =>
    intro r hr
    simp only [topOk, Bool.and_eq_true] at hr
    obtain ⟨hrow, hrest⟩ := hr
    obtain ⟨ih1, ih2⟩ := ih (diffRow r) hrest
    refine ⟨fun s hs j hj => ?_, by rw [row_succ']; exact ih2⟩
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · simp only [row] at hj ⊢
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
      rcases hrow with hlt | hmod
      · omega
      have hbit : (orShifts (maskOf r) K).testBit j = true := by
        have h1 : (orShifts (maskOf r) K % 2 ^ (r.length + 1 - K)).testBit j = true := by
          rw [hmod, Nat.testBit_two_pow_sub_one]; simp; omega
        rw [Nat.testBit_mod_two_pow] at h1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact h1.2
      obtain ⟨h, hh, hb⟩ := (testBit_orShifts _ K j).1 hbit
      exact ⟨h, hh, (testBit_maskOf r (j + h)).1 hb⟩
    · obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [row_succ'] at hj ⊢
      exact ih1 s' (by omega) j hj

/-! ### Entries above 1 stay in the first 400 columns -/

theorem w3_planes_small : w3P1 >>> 400 = 0 ∧ w3P2 >>> 400 = 0 := by decide +kernel

/-- From entry 400 on, every entry is 0 or 1. -/
theorem witness3_tail_le (j : ℕ) (hj : 400 ≤ j) : witness3 j ≤ 1 := by
  have hj' : j = 400 + (j - 400) := by omega
  have h1 : w3P1.testBit j = false := by
    rw [hj', ← Nat.testBit_shiftRight, w3_planes_small.1, Nat.zero_testBit]
  have h2 : w3P2.testBit j = false := by
    rw [hj', ← Nat.testBit_shiftRight, w3_planes_small.2, Nat.zero_testBit]
  unfold witness3
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> omega

/-- To the right of column 400 the triangle holds only 0 and 1. -/
theorem witness3_right_le (i c : ℕ) (hc : 400 ≤ c) : val witness3 i c ≤ 1 := by
  have : val witness3 i c = val (fun m => min (witness3 m) 1) i c :=
    val_congr fun k hk1 _ => (min_eq_left (witness3_tail_le k (by omega))).symm
  rw [this]
  exact val_le (fun m => min_le_right _ _) i c

/-- The first 456 entries of {lit}`witness3` as a list: enough for rows 0 to 32 over the first
400 columns and a window beyond. -/
def witness3List : List ℕ := (List.range 456).map witness3

theorem witness3_topOk : topOk 24 witness3List 32 = true := by decide +kernel

theorem witness3List_getD (n : ℕ) (hn : n < 456) : witness3List.getD n 0 = witness3 n := by
  simp [witness3List, List.getD_eq_getElem?_getD, hn]

theorem witness3_val_list (i j : ℕ) (hij : j + i < 456) :
    (row witness3List i)[j]? = some (val witness3 i j) := by
  have hlen : witness3List.length = 456 := by simp [witness3List]
  rw [row_eq_val witness3List i j (by omega)]
  congr 1
  exact val_congr fun k _ hk => witness3List_getD k (by omega)

/-- In rows 0 to 31, every window of 24 holds an entry that is neither 0 nor 3. -/
theorem witness3_top_windows (i j : ℕ) (hi : i < 32) (hij : j + i + 24 ≤ 20597) :
    ∃ h < 24, val witness3 i (j + h) ≠ 0 ∧ val witness3 i (j + h) ≠ 3 := by
  by_cases hj : j < 400
  · have hlen : (row witness3List i).length = 456 - i := by
      rw [length_row]; simp [witness3List]
    obtain ⟨h, hh, x, hx, hx0, hx3⟩ :=
      (topOk_sound 24 32 witness3List witness3_topOk).1 i hi j (by omega)
    rw [witness3_val_list i (j + h) (by omega), Option.some.injEq] at hx
    exact ⟨h, hh, hx ▸ hx0, hx ▸ hx3⟩
  · obtain ⟨h, hh, hodd⟩ := witness3_odd i j (by omega)
    have := witness3_right_le i (j + h) (by omega)
    exact ⟨h, hh, by omega, by omega⟩

/-- From row 32 on, every entry of the triangle is at most 1. -/
theorem witness3_deep_le (i c : ℕ) (hi : 32 ≤ i) : val witness3 i c ≤ 1 := by
  have h32 : ∀ m, val witness3 32 m ≤ 1 := by
    intro m
    by_cases hm : m < 400
    · have hx := witness3_val_list 32 m (by omega)
      exact (topOk_sound 24 32 witness3List witness3_topOk).2 _ (List.mem_of_getElem? hx)
    · exact witness3_right_le 32 m (by omega)
  obtain ⟨s, rfl⟩ : ∃ s, i = 32 + s := ⟨i - 32, by omega⟩
  rw [val_add]
  exact val_le h32 s c

/-- A 2 survives to row 31. -/
theorem witness3_two_at_row_31 : val witness3 31 237 = 2 := by
  have h := witness3_val_list 31 237 (by norm_num)
  have hc : (row witness3List 31)[237]? = some 2 := by decide +kernel
  rw [hc, Option.some.injEq] at h
  exact h.symm

/-- The hypotheses of {lit}`deterministic_criterion_uniform` hold for {lit}`witness3` with
{lit}`M = 2`, {lit}`L = K = 24`, {lit}`N = 20597` and {lit}`N' = 0`. -/
theorem uniform_hypotheses_satisfiable_four :
    let M := 2; let L := 24; let N := 20597; let N' := 0; let K := 24
    2 ^ M * (2 * L + 1) + M * (6 * L * 8 ^ M + K + 10 * L * 2 ^ M) < N - N' ∧
    (∀ j < N, val witness3 0 j ≤ 2 ^ M) ∧
    (∀ i j, j + i + L ≤ N → ∃ h < L, val witness3 i (j + h) ≠ 0) ∧
    (∀ d i j k, 2 ≤ d → d ≤ 2 ^ M →
      i ≤ M * (6 * L * 8 ^ M + K + 10 * L * 2 ^ M) → K ≤ k →
      N' ≤ j → j + i + k ≤ N →
      ∃ h < k, val witness3 i (j + h) ≠ 0 ∧ val witness3 i (j + h) ≠ d) := by
  intro M L N N' K
  refine ⟨by norm_num, fun j _ => witness3_le j, fun i j hij => ?_, ?_⟩
  · obtain ⟨h, hh, hodd⟩ := witness3_odd i j hij
    exact ⟨h, hh, by omega⟩
  · intro d i j k hd hd4 _ hk _ hjk
    have h4 : 2 ^ M = 4 := rfl
    by_cases hd3 : d = 3
    · subst hd3
      by_cases hi : i < 32
      · obtain ⟨h, hh, h0, h3⟩ := witness3_top_windows i j hi (by omega)
        exact ⟨h, by omega, h0, h3⟩
      · obtain ⟨h, hh, hodd⟩ := witness3_odd i j (by omega)
        have := witness3_deep_le i (j + h) (by omega)
        exact ⟨h, by omega, by omega, by omega⟩
    · obtain ⟨h, hh, hodd⟩ := witness3_odd i j (by omega)
      exact ⟨h, by omega, by omega, by omega⟩

/-- The criterion decides the bottom entry of {lit}`witness3`'s triangle: it is 0. Parity alone
leaves 0, 2 and 4. -/
theorem witness3_bottom : val witness3 20596 0 = 0 := by
  obtain ⟨hbig, hi, hii, hiii⟩ := uniform_hypotheses_satisfiable_four
  have h := deterministic_criterion_uniform witness3 2 24 20597 0 24 (by norm_num) (by norm_num)
    (by norm_num) hbig hi hii hiii
  rw [show 20597 - 1 = 20596 from rfl] at h
  have := witness3_bottom_even
  omega

end Tessella.Proofs.GilbreathTowers
