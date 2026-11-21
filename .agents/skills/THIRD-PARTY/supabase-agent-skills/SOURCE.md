# Third-party skills vendored here: Supabase

Source: https://github.com/supabase/agent-skills at commit `c9be0e931b7930f7d02126d04774d904c381e7d7`, MIT licence (`LICENSE` beside this file, with its copyright notice, which the licence requires us to keep). Vendored 2026-11-21 by copying the files of these two directories unchanged: `../supabase/` and `../supabase-postgres-best-practices/`.

**Never edit them here**: update by re-vendoring from a newer commit and say so in the change. A skill is text an agent obeys, so they were read and scanned first for commands that fetch and run code, network calls and destructive steps (none; the few hits are SQL examples and security advice in the documentation itself; the only hosts are github.com, supabase.com, postgresql.org and mcp.supabase.com).

Why (the cloud factory, decision 0070): `supabase` covers the products we will use (database, queues, vault, edge functions, auth, client libraries); `supabase-postgres-best-practices` covers schema, migrations, row-level security and the privileges of the roles the queue and the workers will use.
