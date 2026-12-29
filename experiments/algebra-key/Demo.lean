theorem same1a (a b c d : Int) : a + b ≤ c + d := sorry
theorem same1b (a b c d : Int) : a - c ≤ d - b := sorry
theorem same2a (x y z : Int) (h : x < y) (g : 0 ≤ z) : x * z ≤ y * z := sorry
theorem same2b (u v w : Int) (g : 0 ≤ u) (h : v < w) : u * v ≤ w * u := sorry
theorem same3a (a b c : Int) (h : a*a + b*b = c*c) : a*b ≤ c := sorry
theorem same3b (c a b : Int) (h : c^2 - b^2 = a^2) : b*a ≤ c := sorry
theorem same4a (n m : Nat) : n < m + 1 := sorry
theorem same4b (m n : Nat) : ¬ (m < n) := sorry
theorem same5a (f : Int → Int) (x y : Int) : f (x + 2*y) = 0 := sorry
theorem same5b (f : Int → Int) (x y : Int) : 0 = f (y + x + y) := sorry
theorem same6a (x y : Int) (h : x = y + 1) (hy : 0 < y) : x * x = y^2 + 2*y + 1 := sorry
theorem same6b (x y : Int) (hy : 1 ≤ y) (h : x - 1 = y) : (y + 1)^2 = x^2 := sorry
theorem same7a (a b c : Rat) (h : a < b) : a + c < b + c := sorry
theorem same7b (a b c : Rat) (h : 0 < b - a) : a + c < c + b := sorry
theorem diff1a (a b c : Int) : a + b ≤ c := sorry
theorem diff1b (a b c : Int) : a + b ≤ c + 1 := sorry
theorem diff2a (a b : Int) (h : a ≤ b) : a ≤ b + 1 := sorry
theorem diff2b (a b : Int) (h : a ≤ b + 1) : a ≤ b := sorry
theorem diff3a (a b : Nat) : a - b + b = a := sorry
theorem diff3b (a b : Int) : a - b + b = a := sorry
theorem diff4a (a b : Int) (h : 0 < a) : a * b ≤ b := sorry
theorem diff4b (a b : Int) (h : 0 < b) : a * b ≤ b := sorry
theorem diff5a (a b : Rat) (h : a < b) : a + 1 ≤ b := sorry
theorem diff5b (a b : Rat) (h : a + 1 ≤ b) : a + 1 ≤ b := sorry
theorem diff6a (a b c : Nat) (h : c ≤ b) : a + (b - c) = a + b - c := sorry
theorem diff6b (a b c : Nat) (h : b ≤ c) : a + (b - c) = a + b - c := sorry
theorem diff7a (x y : Int) : x * x ≤ y * y := sorry
theorem diff7b (x y : Int) : x ≤ y := sorry
theorem diff8a (a b c : Int) (h : a ≤ b) : a * c ≤ b * c := sorry
theorem diff8b (a b c : Int) (h : b ≤ a) : a * c ≤ b * c := sorry
theorem diff9a (x y : Int) : 0 ≤ x - y := sorry
theorem diff9b (x y : Int) : 0 ≤ x - x := sorry
