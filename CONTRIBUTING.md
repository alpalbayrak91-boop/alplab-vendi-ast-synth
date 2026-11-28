# Contributing to alplab-vendi-ast-synth

Contributions are welcome under the MIT License.

1. **Zero External Runtime Dependencies**: Keep `dependencies = []` (Python 3.10+ standard library only).
2. **Safety & Determinism**: Never invoke `exec()`, `eval()`, or `compile()` on untrusted candidate ASTs; run `python3 -Werror -m unittest discover -s tests -p "test_*.py" -v` before opening a pull request.
3. **Formal Verification**: Verify all standalone Lean 4 modules with `lean --trust=0 -DwarningAsError=true` (`0 sorryAx`).
4. **Generative AI Disclosure**: Disclose any generative AI assistance in pull requests and commit trailers (`GenAI-Use:`) per [NLnet GenAI Policy v2.0](https://nlnet.nl/foundation/policies/generativeAI/).
