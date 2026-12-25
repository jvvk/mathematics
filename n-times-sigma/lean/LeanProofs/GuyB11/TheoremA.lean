import LeanProofs.GuyB11.Basic

/-!
# Guy B11, ledger L17 (Fable round 5, Theorem A)

For a solution `(x, y)` with `G = gcd x y`, `L = lcm x y`, `x = G m`, `y = G n`:

* `thmA_int`: `k = σ(x)/n = σ(y)/m` is an integer;
* `thmA_gcd_lcm`: `σ(x) σ(y) = σ(G) σ(L)`;
* `thmA_sq`: `k^2 m n = σ(G) σ(L)`;
* `thmA_lower`: `k ≥ σ(G) + 1`, via `sigma_ratio_strict`: `I(G) < I(L)` when `G` properly divides `L`.

The proof follows the source. In (d) the source uses `I(L)/I(G) = ∏ θ_p > 1`; here the strict
inequality comes directly from mapping the divisors of `G` into those of `L` by `d ↦ t d`
(`L = G t`), which avoids the per-prime factors.
-/

namespace GuyB11

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- If `G ∣ L` and `G ≠ L` then `σ(G)/G < σ(L)/L`, i.e. `L σ(G) < G σ(L)`. -/
theorem sigma_ratio_strict {G L : ℕ} (hG : 0 < G) (hGL : G ∣ L) (hne : G ≠ L) (hL : 0 < L) :
    L * σ 1 G < G * σ 1 L := by
  obtain ⟨t, rfl⟩ := hGL
  have ht : 2 ≤ t := by
    rcases t with _ | _ | t
    · simp at hL
    · simp at hne
    · omega
  have hinj : Set.InjOn (fun d => t * d) (G.divisors : Set ℕ) := fun a _ b _ h =>
    Nat.eq_of_mul_eq_mul_left (by omega) h
  have h1 : (1 : ℕ) ∉ G.divisors.image (fun d => t * d) := by
    intro h
    obtain ⟨d, hd, hd1⟩ := mem_image.1 h
    have : 1 ≤ d := Nat.pos_of_mem_divisors hd
    nlinarith
  have hsub : insert 1 (G.divisors.image (fun d => t * d)) ⊆ (G * t).divisors := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact Nat.one_mem_divisors.2 (by omega)
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 hz
      rw [Nat.mem_divisors] at hd ⊢
      exact ⟨by rw [mul_comm G t]; exact Nat.mul_dvd_mul_left t hd.1, by omega⟩
  have hsum : 1 + t * σ 1 G ≤ σ 1 (G * t) := by
    rw [sigma_one_apply, sigma_one_apply, mul_sum]
    calc 1 + ∑ d ∈ G.divisors, t * d
        = ∑ z ∈ insert 1 (G.divisors.image (fun d => t * d)), z := by
          rw [sum_insert h1, sum_image hinj]
      _ ≤ ∑ z ∈ (G * t).divisors, z := sum_le_sum_of_subset hsub
  nlinarith

/-- Notation of Theorem A: `x = G m`, `y = G n` with `m, n` coprime. -/
theorem thmA_int {x y : ℕ} (hs : IsSol x y) :
    ∃ k, σ 1 x = k * (y / Nat.gcd x y) ∧ σ 1 y = k * (x / Nat.gcd x y) := by
  obtain ⟨hx, hy, -, hA⟩ := hs
  set G := Nat.gcd x y
  have hG : 0 < G := Nat.gcd_pos_of_pos_left y hx
  have cop : (x / G).Coprime (y / G) := Nat.coprime_div_gcd_div_gcd hG
  have ex : x = G * (x / G) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
  have ey : y = G * (y / G) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
  have hn : 0 < y / G := Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right x y)) hG
  have e1 : (x / G) * σ 1 x = (y / G) * σ 1 y := by
    have : G * ((x / G) * σ 1 x) = G * ((y / G) * σ 1 y) := by
      simp only [A] at hA
      calc G * ((x / G) * σ 1 x) = (G * (x / G)) * σ 1 x := by ring
        _ = x * σ 1 x := by rw [← ex]
        _ = y * σ 1 y := hA
        _ = (G * (y / G)) * σ 1 y := by rw [← ey]
        _ = G * ((y / G) * σ 1 y) := by ring
    exact Nat.eq_of_mul_eq_mul_left hG this
  have hd : y / G ∣ σ 1 x := cop.symm.dvd_of_dvd_mul_left ⟨σ 1 y, by rw [← e1]⟩
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, by rw [hk, mul_comm], ?_⟩
  have : (y / G) * σ 1 y = (y / G) * (k * (x / G)) := by rw [← e1, hk]; ring
  exact Nat.eq_of_mul_eq_mul_left hn this

/-- Theorem A (b). -/
theorem thmA_gcd_lcm {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    σ 1 x * σ 1 y = σ 1 (Nat.gcd x y) * σ 1 (Nat.lcm x y) :=
  mult_gcd_lcm isMultiplicative_sigma hx hy

theorem lcm_eq {x y : ℕ} (hx : 0 < x) :
    Nat.lcm x y = Nat.gcd x y * (x / Nat.gcd x y) * (y / Nat.gcd x y) := by
  have hG : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y hx
  have h := Nat.gcd_mul_lcm x y
  have ex := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have ey := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  apply Nat.eq_of_mul_eq_mul_left hG
  rw [h]
  calc x * y = (Nat.gcd x y * (x / Nat.gcd x y)) * (Nat.gcd x y * (y / Nat.gcd x y)) := by
        rw [ex, ey]
    _ = _ := by ring

/-- Theorem A (c), in integers: `k^2 m n = σ(G) σ(L)`. -/
theorem thmA_sq {x y k : ℕ} (hs : IsSol x y) (hkx : σ 1 x = k * (y / Nat.gcd x y))
    (hky : σ 1 y = k * (x / Nat.gcd x y)) :
    k ^ 2 * ((x / Nat.gcd x y) * (y / Nat.gcd x y)) =
      σ 1 (Nat.gcd x y) * σ 1 (Nat.lcm x y) := by
  rw [← thmA_gcd_lcm hs.1.ne' hs.2.1.ne', hkx, hky]
  ring

/-- Theorem A (d): `k ≥ σ(G) + 1`. -/
theorem thmA_lower {x y k : ℕ} (hs : IsSol x y) (hkx : σ 1 x = k * (y / Nat.gcd x y))
    (hky : σ 1 y = k * (x / Nat.gcd x y)) : σ 1 (Nat.gcd x y) + 1 ≤ k := by
  have hsq := thmA_sq hs hkx hky
  obtain ⟨hx, hy, hne, -⟩ := hs
  set G := Nat.gcd x y
  set m := x / G
  set n := y / G
  have hG : 0 < G := Nat.gcd_pos_of_pos_left y hx
  have hL := lcm_eq (y := y) hx
  have ex : x = G * m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)).symm
  have ey : y = G * n := (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)).symm
  have hm : 0 < m := by rcases Nat.eq_zero_or_pos m with h | h <;> [simp [h] at ex; exact h]; omega
  have hn : 0 < n := by rcases Nat.eq_zero_or_pos n with h | h <;> [simp [h] at ey; exact h]; omega
  have hmn : m * n ≠ 1 := by
    intro h1
    have h1m := Nat.eq_one_of_mul_eq_one_right h1
    have h1n := Nat.eq_one_of_mul_eq_one_left h1
    exact hne (by rw [ex, ey, h1m, h1n])
  have hLpos : 0 < Nat.lcm x y := Nat.lcm_pos hx hy
  have hGL : G ≠ Nat.lcm x y := by
    intro h
    rw [hL, mul_assoc] at h
    have : G * 1 = G * (m * n) := by rw [mul_one]; exact h
    exact hmn (Nat.eq_of_mul_eq_mul_left hG this).symm
  have hstrict := sigma_ratio_strict hG (((Nat.gcd_dvd_left x y).trans (Nat.dvd_lcm_left x y))) hGL hLpos
  -- k^2 L = G σ(G) σ(L) > σ(G)^2 L
  have h1 : k ^ 2 * Nat.lcm x y = σ 1 G * (G * σ 1 (Nat.lcm x y)) := by
    calc k ^ 2 * Nat.lcm x y = k ^ 2 * (G * m * n) := by rw [hL]
      _ = G * (k ^ 2 * (m * n)) := by ring
      _ = G * (σ 1 G * σ 1 (Nat.lcm x y)) := by rw [hsq]
      _ = _ := by ring
  have hσG : 0 < σ 1 G := sigma_pos_iff.2 hG
  have h2 : σ 1 G * (Nat.lcm x y * σ 1 G) < k ^ 2 * Nat.lcm x y := by
    rw [h1]; exact Nat.mul_lt_mul_of_pos_left hstrict hσG
  have h3 : (σ 1 G) ^ 2 < k ^ 2 := by
    have : (σ 1 G) ^ 2 * Nat.lcm x y < k ^ 2 * Nat.lcm x y := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right this
  have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).1 h3
  omega

end GuyB11
