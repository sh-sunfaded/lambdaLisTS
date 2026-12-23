SHAPES = {
 'A_nontail': '(defn f (n : number) : number (if (= n 0) 0 (+ 1 (f (- n 1)))))',
 'B_tail': '(defn f (n : number) : number (if (= n 0) 0 (f (- n 1))))',
 'C_mutual_tail': '(defn f (n : number) : number (if (= n 0) 0 (g (- n 1))))\n(defn g (n : number) : number (if (= n 0) 1 (f (- n 1))))',
 'D_nontail_via_tail_helper': '(defn f (n : number) : number (if (= n 0) 0 (+ 1 (h (- n 1)))))\n(defn h (m : number) : number (f m))',
 'E_tail_chain_nonrec': '(defn f (n : number) : number (if (= n 0) (g 0) (+ 1 (f (- n 1)))))\n(defn g (x : number) : number (h x))\n(defn h (x : number) : number (k x))\n(defn k (x : number) : number x)',
 'F_nontail_chain_nonrec': '(defn f (n : number) : number (if (= n 0) (+ 0 (g 0)) (+ 1 (f (- n 1)))))\n(defn g (x : number) : number (+ 0 (h x)))\n(defn h (x : number) : number x)',
 'G_lambda_rec': '(defn f (n : number) : number (if (= n 0) 0 (+ 1 ((fn (m : number) : number (f m)) (- n 1)))))',
 'H_hof_map': '(defn f (n : number) : number (if (= n 0) 0 (+ 1 (fold-left (map (array (- n 1)) f) 0 (fn (a : number) (b : number) : number (+ a b))))))',
 'I_let_rhs': '(defn f (n : number) : number (if (= n 0) 0 (let [r (f (- n 1))] r)))',
 'J_tail_in_match': '(defn f (n : number) : number (match (= n 0) [true 0] [false (f (- n 1))]))',
}
