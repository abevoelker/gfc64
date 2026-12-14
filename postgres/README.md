# GFC64 for Postgres

*Experimental.* FF1 and Crockford base32 in PL/pgSQL, plus a `BEFORE INSERT`
trigger that fills a code column from the row's primary key. It gives the
same codes as the [Ruby](https://github.com/abevoelker/gfc64/tree/master/ruby) and [Rust](https://github.com/abevoelker/gfc64/tree/master/rust) versions, whatever
inserts the row: an app in any language, raw SQL, `COPY` or `psql`.

It needs only `pgcrypto`, so it runs on Amazon RDS and Aurora (no custom C
extension).

## Setup

Run [`gfc64_postgres.sql`](gfc64_postgres.sql) once in your database, as the
role that should own the functions and the key:

```sh
psql -f gfc64_postgres.sql
```

With the Ruby gem, a Rails migration can load it: see
[the gem's README](https://github.com/abevoelker/gfc64/tree/master/ruby#postgres-database-side-codes).

Add the key, the same one your app uses, once per environment. Don't put it
in a migration file:

```sql
INSERT INTO gfc64_keys VALUES ('default', decode('<the 64 hex characters>', 'hex'));
```

Then give a table a code column and the trigger:

```sql
CREATE TABLE invoices (id bigserial PRIMARY KEY, number text NOT NULL UNIQUE);

CREATE TRIGGER invoices_number BEFORE INSERT ON invoices FOR EACH ROW
  EXECUTE FUNCTION gfc64_assign_code('number', 'default', 'invoices.number', 'APP-', '8', '4');

INSERT INTO invoices DEFAULT VALUES RETURNING number; -- like APP-TCNH-R99B
```

## The trigger

- **Arguments:** column, key name, tweak, prefix, length, group size, and
  the primary-key column (`id` by default). The tweak, prefix, length and
  group size must match the app's. A code that's already set is kept, so the
  app and the trigger can both assign codes.
- **No race:** in a `BEFORE INSERT` trigger the id's default (`nextval`) has
  already been applied, so the trigger encrypts the row's real id.
- **Speed:** roughly 0.5 ms per row; fine for normal inserts, minutes for
  millions of rows.

## Functions

- `gfc64_ff1(key, tweak, radix, length, value, decrypting)`: FF1 on a whole
  number. The key and tweak are `bytea`.
- `gfc64_crockford_encode(value, length, group)`
- `gfc64_crockford_decode(text, length)`: forgiving, NULL for anything that
  isn't a code. It doesn't strip prefixes.

Check characters, lists of group sizes, other alphabets and the Feistel
cipher aren't in the SQL.

## The key lives in the database

`gfc64_keys` is readable only by its owner, and the trigger function reads
it as `SECURITY DEFINER`, so the app's role can insert but can't select the
key. It's still in backups and replicas, and readable by the owner role;
that's the price of a trigger.

## How it is checked

The Ruby version's specs run all nine of NIST's FF1 samples in SQL, and
compare SQL codes and the trigger's with the gem's. They need a database,
and leave nothing behind in it:

```sh
cd ruby
export GFC64_PG_URL=postgres://user:password@localhost/some_test_database
bundle install
bundle exec rspec
```

The gem ships a copy of the SQL. After changing it here, run
`bundle exec rake sql` in `ruby/` to update the copy; a spec fails if they
differ.

## License

MIT, with the [disclaimer and notes](../README.md#disclaimer) in the main
README.
