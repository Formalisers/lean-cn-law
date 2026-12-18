# Experimental Lean term preview

This is an opt-in, read-only editor preview for indexed `use_term` references.
It runs the actual Lean language server on the editor buffer with the necessary
imports inserted in memory. It never edits either the saved file or the editor
buffer. It is not yet a replacement for the repository's normal build or CI.

To try it in an isolated VS Code workspace on macOS or Linux:

1. Use a full locked terminology index (`modules: ["CnLaw"]`, clean, exact commit)
   with provider modules already built. Start a separate VS Code instance with
   `CNLAW_TERM_PREVIEW_INDEX` set to the absolute path of that index and
   `CNLAW_TERM_PREVIEW_REVISION` set to its expected 40-character revision.
   A separate user-data directory gives the new process that environment.
2. In that workspace only, add `"lean4.envPathExtensions": ["tools/lean-preview"]`
   and reload the window. The launcher intercepts only `lake serve`, and only
   when both variables are set. Everything else still runs the real Lake.
3. Remove that workspace setting and reload to revert. No global settings
   or Lean extension files are changed.

Diagnostics, hover, definition locations, and InfoView's built-in goals,
error details and go-to requests are mapped to source coordinates. The same
preview applies to `use_term` inside `formalized_article`; it does not change the
article's syntax, interpretation or exported model.
When an index is stale, ambiguous or cyclic, imports are not injected; Lean
checks the original text and the cause is logged in the Lean output. This
prototype intentionally does not run unsupported position-sensitive features
(for example code actions, other widget RPCs, or semantic tokens) on buffers with
generated imports rather than displaying wrong locations or writing edits.
It is not enabled by the repository.
