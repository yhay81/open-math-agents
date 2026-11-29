# Independent SAT certificates for the final 31 profile cases

The table contains the residual profiles from the [125-site computation](../cyclic125/README.md). The solver in the present check uses the original 125 point variables, their cyclic AP exclusions, the exact five-site column counts, and independent truth tables of admissible 25-site rows. Every listed profile has a separate proof of contradiction checked with ordinary integer operations. The last available CaDiCaL from the project's Lean toolchain was used for this replay. A separate 64-point satisfiable control was checked against all 15,500 directed progressions.

Run the Python command below with the path to CaDiCaL as its first argument. Each temporary instance is regenerated. The proof checker accepts only positive reverse-unit-propagation hints and verifies a derivation of the empty clause.

```sh
python3 replay_profiles.py /path/to/cadical residual.tsv
```

[Instance generation](cube_cnf.py) · [Proof checker](check_rup.py) · [Recorded hashes of all 31 proofs](verification.txt)
